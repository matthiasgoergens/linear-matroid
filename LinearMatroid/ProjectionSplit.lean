import LinearMatroid.MatchingAdvice
import LinearMatroid.SampleCut
import LinearMatroid.Noisy

/-! Splitting overlapping projections by peeling duplicate labels.
See PROJECTION_SPLIT.md. -/
namespace LinearMatroid.ProjectionSplit
open Classical MatchingAdvice
variable {α : Type}
noncomputable section

/-- One edge per duplicated label, joining two of its rows. -/
def hit (p : Mask α) (e : α × α) := if (p e.1 ↔ p e.2) then 0 else 1

theorem fair (l : List α) (e : α × α) (m : e.1 ∈ l) (ne : e.1 ≠ e.2) :
    2 * SampleCut.mass l (fun p => hit p e) = 2^l.length := by
  have one : (fun p => hit p e + hit (SampleCut.flip e.1 p) e) =
      (fun _ : Mask α => 1) := by
    funext p
    by_cases x : p e.1 <;> by_cases y : p e.2 <;>
      simp [hit,SampleCut.flip,x,y,Ne.symm ne]
  have c (xs : List α) : SampleCut.mass xs (fun _ => 1) = 2^xs.length := by
    induction xs with
    | nil => simp [SampleCut.mass]
    | cons x xs ih => simp [SampleCut.mass,ih,Nat.pow_succ]; omega
  rw [Nat.two_mul]
  conv => lhs; rhs; rw [← SampleCut.symmetry l e.1 m (fun p => hit p e)]
  rw [← SampleCut.linear,one,c]

theorem half (l : List α) (es : List (α × α))
    (h : ∀ e ∈ es, e.1 ∈ l ∧ e.1 ≠ e.2) :
    ∃ p : Mask α, es.length ≤ 2 * mass es (hit p) := by
  have eq : 2 * SampleCut.mass l (fun p => mass es (hit p)) =
      2^l.length * es.length := by
    induction es with
    | nil =>
      have z : SampleCut.mass l (fun _ => 0) = 0 := by
        induction l <;> simp_all [SampleCut.mass]
      simp [mass,z]
    | cons e es ih =>
      obtain ⟨⟨a,b⟩,tail⟩ := List.forall_mem_cons.mp h
      simp only [mass,List.map_cons,List.sum_cons,SampleCut.linear,Nat.mul_add,
        List.length_cons,Nat.mul_one] at *
      rw [fair l e a b,ih tail,Nat.add_comm]
  have witness (xs : List α) (f : Mask α → Nat) (k : Nat)
      (le : 2^xs.length * k ≤ 2 * SampleCut.mass xs f) :
      ∃ p, k ≤ 2*f p := by
    induction xs generalizing f with
    | nil => exact ⟨_,by simpa [SampleCut.mass] using le⟩
    | cons x xs ih =>
      rw [List.length_cons,Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc,
        SampleCut.mass] at le
      by_cases b : 2^xs.length*k ≤ 2 * SampleCut.mass xs f
      · exact ih _ b
      obtain ⟨p,hp⟩ := ih (fun p => f (SampleCut.flip x p)) (by omega)
      exact ⟨_,hp⟩
  exact witness l (fun p => mass es (hit p)) _ (Nat.le_of_eq eq.symm)

/-- Each split duplicated across both children decreases the excess
occurrence count at that label by exactly one. -/
theorem drop (a b : Nat) :
    (a-1)+(b-1)+(if 0 < a ∧ 0 < b then 1 else 0) = a+b-1 := by
  split <;> omega

/-- Parameters are remaining depth, assigned witnesses, excess
occurrences, and the best nonnegative score available. -/
inductive Split (penalty : Nat) : Nat → Nat → Nat → Nat → Prop where
  | endNode (m e z) : Split penalty 0 m e z
  | fork {h m e z shared a b u v : Nat}
      (count : a+b = m) (decay : 2*(u+v)+shared ≤ 2*e)
      (score : m ≤ z + penalty*shared)
      (l : Split penalty h a u z) (r : Split penalty h b v z) :
      Split penalty (h+1) m e z

theorem account {p h m e z : Nat} (tree : Split p h m e z) :
    h*m + z ≤ 2^h*z + p*(2*e) := by
  induction tree with
  | endNode => simp
  | @fork h m e z shared a b u v eq decay score _ _ l r =>
    have d := Nat.mul_le_mul_left p decay
    rw [Nat.mul_add, Nat.mul_add 2, Nat.mul_add] at d
    rw [Nat.succ_mul,← eq,Nat.mul_add,Nat.pow_succ, Nat.mul_comm _ 2,
      Nat.mul_assoc 2]
    omega

theorem profit {p h m e z : Nat} (tree : Split p h m e z)
    (room : 2*p*e + m ≤ h*m) : m ≤ 2^h*z := by
  have q := account tree
  rw [Nat.mul_left_comm p,← Nat.mul_assoc] at q
  omega

/-- At a split node remove all common labels. At most one assigned
target per removed label is lost, and each mistake is charged once. -/
theorem deletion (m w removed errors : Nat)
    (live : m ≤ w + removed) (wrong : errors ≤ removed) :
    m + 95*errors ≤ w + 96*removed := by omega

/-- Enough rank remains with bounded incidence after contracting
high-load labels. Here t is the uniform guarantee, s the size of
the context already used, h the extra contractions, and r the
combined residual rank. -/
theorem leftover (t s h r d R : Nat) (pos : 0 < d)
    (budget : 4*R ≤ d*t) (paid : d*h ≤ R)
    (small : 2*s ≤ t) (cover : t ≤ s+h+r) : t ≤ 4*r := by
  have a : 4*h ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ paid) budget
  omega

/-- First b labels on each of N permutations. Late wins give W
assigned labels summed over the permutations. The uniform prefix
support estimate (b+1)L ≤ (n-b)R N suffices for a good ratio. -/
theorem ratio (W L b n R N : Nat)
    (late : b*N ≤ W) (volume : (b+1)*L ≤ (n-b)*R*N) :
    b*(b+1)*L ≤ n*R*W := by
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ volume)
  rw [Nat.mul_left_comm b, Nat.mul_comm b N]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right R (Nat.sub_le _ _)) (by rwa [Nat.mul_comm])

/-- Winners of a quotient projected by contraction still win
after the same common suspension in the original problem. -/
theorem certify (M Q : Rank α) (P H : Mask α)
    (safe : ∀ X x, Q.r X < Q.r (add x X) → M.r X < M.r (add x X))
    (x : α) (t : List α)
    (win : LocalOrder.pick Q P (fun i => ¬ H i) x t) :
    takeItem M (fun i => ¬ H i) x t := by
  exact ⟨win.1, Rank.smaller (fun _ h => Or.inr h) (safe _ _ win.2)⟩

end
end LinearMatroid.ProjectionSplit
