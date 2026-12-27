import LinearMatroid.CapPacking

/-! Only cuts inside the local interval matter. Consecutive refinement
then propagates interval inclusion along every surviving walk. -/
namespace LinearMatroid.BracketRadius
open CapPacking

/-- Along a path in a perfect tree, early splits are all multiples
of the scale of the remaining subtree, relative to the root. -/
theorem coarse (h k b x v : Nat) (mem : v ∈ path h b x) :
    (∃ j, v = b + 2^k * j) ∨ v ∈ (path h b x).drop (h-k) := by
  induction h generalizing b with
  | zero => simp [path] at mem
  | succ h ih =>
    by_cases small : h < k
    · right
      simpa [show h+1-k = 0 by omega] using mem
    obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (show k ≤ h by omega)
    have power : 2^h = 2^k * 2^d := by rw [r,Nat.pow_add]
    rw [path] at mem ⊢
    simp only [List.mem_cons] at mem
    rcases mem with eq|m
    · exact .inl ⟨2^d, by rw [eq,power]⟩
    rcases ih _ m with ⟨j,hj⟩|hm
    · left
      split at hj
      · exact ⟨j,hj⟩
      · exact ⟨2^d+j,by rw [hj,power,Nat.mul_add,Nat.add_assoc]⟩
    · right
      rw [show h+1-k = (h-k)+1 by omega,List.drop_succ_cons]
      exact hm

theorem unique (b w j i l u : Nat) (narrow : u-l < w)
    (a : l ≤ b+w*j) (c : b+w*j ≤ u)
    (d : l ≤ b+w*i) (e : b+w*i ≤ u) : b+w*j = b+w*i := by
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · have := Nat.mul_le_mul_left w lt
    rw [Nat.mul_succ] at this
    omega
  · rw [eq]
  · have := Nat.mul_le_mul_left w gt
    rw [Nat.mul_succ] at this
    omega

def Inside (l u x : Nat) := l ≤ x ∧ x ≤ u

theorem short_list (h k b x l u : Nat) (small : u-l < 2^k) :
    ∃ ys : List Nat, ys.length ≤ k+1 ∧
      ∀ v ∈ path h b x, Inside l u v → v ∈ ys := by
  let tail := (path h b x).drop (h-k)
  have size : tail.length ≤ k := by
    simp [tail,path_length]; omega
  by_cases existsCut : ∃ j, Inside l u (b+2^k*j)
  · obtain ⟨j,hj⟩ := existsCut
    refine ⟨(b+2^k*j)::tail,by simp; omega,?_⟩
    intro v mem hv
    rcases coarse h k b x v mem with ⟨i,rfl⟩|m
    · exact List.mem_cons.mpr (.inl (unique b _ i j l u small hv.1 hv.2 hj.1 hj.2))
    · exact List.mem_cons_of_mem _ m
  · refine ⟨tail,by omega,?_⟩
    intro v mem hv
    rcases coarse h k b x v mem with ⟨i,rfl⟩|m
    · exact False.elim (existsCut ⟨i,hv⟩)
    · exact m

/-- The only possible failed inclusion after ruling out both
forecasts has the source strictly before the target's new slot range. -/
theorem separated (a b p z l u q : Nat)
    (source : Inside a b p) (target : Inside l u q) (edge : p ≤ q)
    (offer : p ≤ z ∧ z ≤ b)
    (low : ¬ Inside l u a) (high : ¬ (l ≤ p ∧ z ≤ u))
    (fail : l < a ∨ b < u) : p < l := by
  unfold Inside at *
  omega

variable {α : Type} (E : α → α → Prop)
inductive Walk : Nat → α → α → Prop
  | nil (x) : Walk 0 x x
  | step {k x y z} : E x y → Walk k y z → Walk (k+1) x z

theorem propagate (I : Nat → α → Nat → Prop)
    (pass : ∀ j x y p, E x y → I (j+1) x p → I j y p)
    {k x y} (w : Walk E k x y) (p : Nat) (m : I k x p) : I 0 y p := by
  induction w with
  | nil => exact m
  | step e _ ih => exact ih (pass _ _ _ p e m)

end LinearMatroid.BracketRadius
