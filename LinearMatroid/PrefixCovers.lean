import LinearMatroid.TreeSpans

/-! Repeated rows represent rational coefficients after scaling. -/
namespace LinearMatroid.PrefixCovers
open Classical LaminarScreen TreeSpans
noncomputable section
variable {α : Type}

def hits (rows : List (Mask α)) (x : α) := sizeOfMask (fun S => S x) rows

theorem bill (rows : List (Mask α)) (B : List α) (d : Nat)
    (cover : ∀ x ∈ B, d ≤ hits rows x) :
    d * B.length ≤ (rows.map (fun S => sizeOfMask S B)).sum := by
  have split (x : α) (t : List α) (R : List (Mask α)) :
      (R.map (fun S => sizeOfMask S (x::t))).sum =
        hits R x + (R.map (fun S => sizeOfMask S t)).sum := by
    induction R with
    | nil => rfl
    | cons S R ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      simp only [hits,sizeOfMask,tally]
      omega
  induction B with
  | nil => simp
  | cons x t ih =>
    rw [split,List.length_cons,Nat.mul_succ]
    have a := cover x (by simp)
    have b := ih (fun y hy => cover y (by simp [hy]))
    omega

/-- B is the greedy basis just before y. Put any row S containing y
first. A tight cover forces S to be full before y. -/
theorem fullNode (M : Rank α) (time : α → Nat) (xs : List α) (full : ∀ x, x ∈ xs)
    (S : Mask α) (R : List (Mask α)) (B : List α) (y : α) (d : Nat)
    (cover : ∀ x ∈ B, d ≤ hits (S::R) x)
    (ind : sizeOfMask S B ≤ M.r (before time S (time y)))
    (rest : ∀ T ∈ R, sizeOfMask T B ≤ M.r T)
    (tight : M.r S + (R.map M.r).sum ≤ d * B.length) :
    M.r (before time S (time y)) = M.r S := by
  have mono := rankMono M xs full (U := before time S (time y))
    (V := S) (fun _ h => h.1)
  have sum (L : List (Mask α)) (h : ∀ T ∈ L, sizeOfMask T B ≤ M.r T) :
      (L.map (fun T => sizeOfMask T B)).sum ≤ (L.map M.r).sum := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (h _ (by simp)) (ih (fun i hi => h i (by simp [hi])))
  have a := bill (S::R) B d cover
  simp only [List.map_cons,List.sum_cons] at a
  have b := sum R rest
  omega

end
end LinearMatroid.PrefixCovers
