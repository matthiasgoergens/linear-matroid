import LinearMatroid.LocalOrder

/-! Decoding a local answer from an exterior and bounding symmetric partner mass. -/
namespace LinearMatroid.OutsideAnswer
open LocalOrder
variable {α : Type}

/-- F records precisely the winners outside S. -/
def exterior (M : Rank α) (S F : Mask α) (xs : List α) :=
  ∀ x t, (∃ a, xs = a ++ x::t) →
    (F x ↔ ¬ S x ∧ takeItem M allItems x t)

theorem decode (M : Rank α) (S F : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (ext : exterior M S F xs)
    (x : α) (t : List α) (atx : ∃ a, xs = a ++ x::t) (inside : S x) :
    takeItem M allItems x t ↔ pick M F S x t := by
  let A : Mask α := fun y => S y ∨ F y
  have safe : ∀ y u, (∃ a, xs = a ++ y::u) →
      (F y → takeItem M allItems y u) ∧ (takeItem M allItems y u → A y) := by
    intro y u pos
    specialize ext y u pos
    unfold A
    grind
  have disj : ∀ y, F y → ¬S y := by
    intro y fy
    obtain ⟨a,b,h⟩ := List.append_of_mem (full y)
    exact ((ext y b ⟨a,h⟩).mp fy).1
  have eq : (fun y => A y ∧ ¬F y) = S := by
    funext y
    unfold A
    specialize disj y
    grind
  have h := residual M xs full F A safe x t atx (fun f => disj x f inside)
  rwa [eq] at h

/-- Only the set of cheaper labels inside S is needed for this bit. -/
theorem sameBit (M : Rank α) (S F : Mask α) (xs ys : List α)
    (fx : ∀ x, x ∈ xs) (fy : ∀ x, x ∈ ys)
    (ex : exterior M S F xs) (ey : exterior M S F ys)
    (x : α) (t u : List α) (px : ∃ a, xs = a ++ x::t)
    (py : ∃ a, ys = a ++ x::u) (inside : S x)
    (same : ∀ y, S y → (y ∈ t ↔ y ∈ u)) :
    takeItem M allItems x t ↔ takeItem M allItems x u := by
  have eq : pool F S t = pool F S u := by
    funext y
    simp only [pool,seen]
    specialize same y
    grind
  rw [decode M S F xs fx ex x t px inside, decode M S F ys fy ey x u py inside]
  simp only [pick,eq]

/-- u is the direction requiring the rarer comparison outcome.
L is a lower bound on its surprise when q ≤ t. -/
theorem product (u v q b t L : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cap : v ≤ 1) (small : u ≤ b) (common : v*q ≤ b)
    (rare : q ≤ t → u*L ≤ b) (pos : 0 ≤ L) (budget : b*L ≤ t) :
    u*v*L ≤ b := by
  by_cases h : q ≤ t
  · have := rare h
    have := Rat.mul_nonneg (Rat.mul_nonneg hu pos) (show 0 ≤ 1-v by grind)
    grind
  · have := Rat.mul_nonneg hv (show 0 ≤ q-u*L by
      have := Rat.mul_nonneg (show 0 ≤ b-u by grind) pos
      grind)
    grind

theorem shortlist (xs : List α) (f : α → Rat) (L b : Rat)
    (bound : ∀ x ∈ xs, f x * L ≤ b) :
    (xs.map f).sum * L ≤ (xs.length : Rat) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := bound x (by simp)
    specialize ih (fun y hy => bound y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add]
    grind

end LinearMatroid.OutsideAnswer
