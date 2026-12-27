import LinearMatroid.SharedPilot
import LinearMatroid.DeletionSpan

/-! Bound joint conditional height by a separate budget for each
possible final witness. The budget need never be queried. -/
namespace LinearMatroid.ContextHeight
open ActiveSpan
open ClosureSpan (Legal)
variable {α : Type} (f : Cost α)

theorem monoGain (a : S α) {x y : S α} (s : inc x y) :
    gain f a x ≤ gain f a y :=
  Nat.sub_le_sub_right (f.mono (a := join a x) (b := join a y)
    (fun i h => Or.imp_right (s i) h)) _

/-- The shared information of q and z after conditioning on a.
Only q must contain a. -/
theorem overlap (a q z x : S α) (aq : inc a q) :
    gain f a x + gain f q z ≤ gain f q x + gain f z x + gain f a z := by
  have s := f.dim (join a x) (join q x) z (fun i h => Or.imp_left (aq i) h)
  have u := f.mono (a := join q z) (b := join (join q x) z)
    (fun i h => Or.imp_left Or.inl h)
  have v := smaller f z (join a z) x (fun i h => Or.inr h)
  have e : join (join a x) z = join (join a z) x := by
    funext i; apply propext; unfold join; grind
  rw [e] at s
  have := total f (join a z) x
  have := total f a x
  have := total f q z
  have := total f q x
  have := total f a z
  omega

abbrev Pool (α : Type) := S α × Nat

def pays (t : Nat) (z q : S α) (p : Pool α) :=
  inc p.1 q ∧ (t + gain f p.1 q ≤ p.2 ∨
    2*t + gain f p.1 z ≤ p.2 + gain f q z + 1)

def value (x : S α) (p : Pool α) := min p.2 (gain f p.1 x)

theorem rise {t : Nat} {a q z x y : S α} {c : Nat}
    (p : pays f t z q (a,c)) (zlow : gain f z x < t)
    (low : gain f q x < t) (up : gain f q x < gain f q (join x y)) :
    value f x (a,c) < value f (join x y) (a,c) := by
  change inc a q ∧ (t + gain f a q ≤ c ∨
    2*t + gain f a z ≤ c + gain f q z + 1) at p
  have b := overlap f a q z x p.1
  have l := f.mono (a := join a x) (b := join q x) (fun i h => Or.imp_left (p.1 i) h)
  have eq : join a q = q := by
    funext i; exact propext ⟨fun h => Or.elim h (p.1 i) id,Or.inr⟩
  have g := total f a q
  rw [eq] at g
  have h := f.dim (join a x) (join q x) y (fun i u => Or.imp_left (p.1 i) u)
  have assoc (v : S α) : join (join v x) y = join v (join x y) := by
    funext i; exact propext or_assoc
  rw [assoc,assoc] at h
  have := total f q x
  have := total f a x
  have := total f q (join x y)
  have := total f a (join x y)
  simp only [value]
  omega

def phi (p : List (Pool α)) (x : S α) := (p.map (value f x)).sum

theorem increase (p : List (Pool α)) (x y : S α)
    (h : ∃ i ∈ p, value f x i < value f (join x y) i) :
    phi f p x < phi f p (join x y) := by
  have weak (l : List (Pool α)) : phi f l x ≤ phi f l (join x y) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      have := monoGain f i.1 (x := x) (y := join x y) (fun _ g => Or.inl g)
      exact Nat.add_le_add (by unfold value; omega) ih
  induction p with
  | nil => simp at h
  | cons i l ih =>
    have := monoGain f i.1 (x := x) (y := join x y) (fun _ g => Or.inl g)
    obtain ⟨j,m,u⟩ := h
    rcases List.mem_cons.mp m with rfl | e
    · exact Nat.add_lt_add_of_lt_of_le u (weak l)
    · exact Nat.add_lt_add_of_le_of_lt (by unfold value; omega) (ih ⟨j,e,u⟩)

def closed (C : S α → Prop) (t : Nat) (x : S α) (i : α) :=
  ¬ ∃ q, C q ∧ gain f q x < t ∧ gain f q x < gain f q (join x (fun j => j = i))

theorem height (C : S α → Prop) (t b : Nat)
    (cover : ∀ z, C z → ∃ p : List (Pool α), (p.map Prod.snd).sum ≤ b ∧
      ∀ q, C q → ∃ i ∈ p, pays f t z q i)
    (l : List α) (legal : Legal (closed f C t) (fun _ => False) l) : l.length ≤ b := by
  cases l with
  | nil => simp
  | cons i l =>
    rw [Legal] at legal
    obtain ⟨z,hz,low,last⟩ := Classical.not_not.mp legal.1
    obtain ⟨p,bound,all⟩ := cover z hz
    have run (a : List α) (ok : Legal (closed f C t) (fun _ => False) a)
        (zlow : gain f z (DeletionSpan.seen a) < t) : a.length ≤ phi f p (DeletionSpan.seen a) := by
      induction a with
      | nil => exact Nat.zero_le _
      | cons j a ih =>
        rw [Legal] at ok
        obtain ⟨q,hq,v,w⟩ := Classical.not_not.mp ok.1
        obtain ⟨u,m,k⟩ := all q hq
        have h := Nat.lt_of_le_of_lt (monoGain f z (x := DeletionSpan.seen a) (y := DeletionSpan.seen (j::a))
          (fun i e => Or.imp_right (List.mem_cons_of_mem _) e)) zlow
        have step := increase f p (DeletionSpan.seen a) (fun i => i = j) ⟨u,m,rise f k h v w⟩
        have e : join (DeletionSpan.seen a) (fun i => i = j) = DeletionSpan.seen (j::a) := by
          funext i; simp [join,DeletionSpan.seen,or_comm]
        rw [e] at step
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih ok.2 h) step)
    obtain ⟨u,m,k⟩ := all z hz
    have step := increase f p (DeletionSpan.seen l) (fun j => j = i) ⟨u,m,rise f k low low last⟩
    have cap (x : S α) (s : List (Pool α)) : phi f s x ≤ (s.map Prod.snd).sum := by
      induction s with
      | nil => exact Nat.le_refl _
      | cons a s ih => exact Nat.add_le_add (Nat.min_le_left _ _) ih
    exact Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (run l legal.2 low) step))
      (Nat.le_trans (cap _ _) bound)

end LinearMatroid.ContextHeight

namespace LinearMatroid.ContextHeight
open SampleCut
variable {α : Type}

/-- Across all binary choices, a coordinate is padded at its opposite
endpoint just as often as at the original endpoint. -/
theorem flipCount (xs ys : List α) (all : ∀ i ∈ ys, i ∈ xs)
    (cost : α → Mask α → Nat) :
    mass xs (fun p => (ys.map fun i => cost i (SampleCut.flip i p)).sum) =
    mass xs (fun p => (ys.map fun i => cost i p).sum) := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [linear,linear,symmetry xs i (all i (by simp)) (cost i),ih (by simp_all)]

theorem opposite (xs : List α) (cost : α → Mask α → Nat) (e : Nat)
    (cap : ∀ p, (xs.map fun i => cost i p).sum ≤ e) :
    ∃ p, (xs.map fun i => cost i (SampleCut.flip i p)).sum ≤ e := by
  apply Classical.byContradiction
  intro none
  have strict (l : List α) (f g : Mask α → Nat) (h : ∀ p, f p < g p) :
      mass l f < mass l g := by
    induction l generalizing f g with
    | nil => exact h _
    | cons i l ih =>
      exact Nat.add_lt_add (ih f g h)
        (ih (fun p => f (SampleCut.flip i p)) (fun p => g (SampleCut.flip i p)) (fun _ => h _))
  have lt := strict xs (fun p => (xs.map fun i => cost i p).sum)
    (fun p => (xs.map fun i => cost i (SampleCut.flip i p)).sum)
    (fun p => Nat.lt_of_le_of_lt (cap p) (Nat.lt_of_not_ge fun h => none ⟨p,h⟩))
  rw [flipCount xs xs (by simp)] at lt
  exact Nat.lt_irrefl _ lt
end LinearMatroid.ContextHeight
