import LinearMatroid.StrictGame
import LinearMatroid.OneCap

/-! A low-rank test where a positive certificate pays for a linear scan. -/
namespace LinearMatroid.WideCap
open Classical PairCert StrictGame OneCap
noncomputable section
variable {α : Type}

def clip (M : Rank α) (h : Nat) (mono : Mono M) : Rank α :=
  cap M M 0 h mono mono (by intros; omega)

theorem value (M : Rank α) (h : Nat) (mono : Mono M) (X : Mask α) :
    (clip M h mono).r X = min h (M.r X) := by simp [clip, cap]

theorem liftWinner (M : Rank α) (h : Nat) (mono : Mono M)
    (A : Mask α) (x : α) (xs : List α)
    (win : takeItem (clip M h mono) A x xs) : takeItem M A x xs := by
  obtain ⟨hx, lt⟩ := win
  rw [value, value] at lt
  exact ⟨hx, by omega⟩

/-- Charge each expensive endpoint only once. -/
theorem endpoints (E : Ground α) (ys : List α) :
    card E (fun y => y ∈ ys) ≤ ys.length := by
  induction ys with
  | nil =>
    unfold card sizeOfMask
    induction E.xs <;> simp_all [tally]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · rw [show (fun z => z ∈ y::ys) = (fun z => z ∈ ys) by
        funext z; simp; grind]
      simp; omega
    rw [show (fun z => z ∈ y::ys) = add y (fun z => z ∈ ys) by
        funext z; simp [add], fresh E h, List.length_cons]
    exact Nat.succ_le_succ ih

/-- Put the complement of the targets' upsets first. The earlier
    retained labels leave room for all d certified winners. -/
theorem scan (h a k d outside r c : Nat)
    (pos : 0 < d) (count : 5*h ≤ outside + a + k)
    (room : r + d ≤ h) (dense : r < h → 2*outside ≤ 9*r)
    (edges : k ≤ c+d) : h + 7*d ≤ 2*c + 2*a := by
  have := dense (by omega)
  omega

/-- S can be taken as the retained labels other than D never appearing
    as expensive endpoints. They can all be placed first. -/
theorem scanLabels (E : Ground α) (M : Rank α) (h : Nat)
    (A D S : Mask α) (ys : List α)
    (size : card E allItems = 5*h)
    (dense : ∀ X, M.r X < h → 2*card E X ≤ 9*M.r X)
    (pos : 0 < card E D)
    (first : ∀ y, ¬A y → ¬D y → y ∉ ys → S y)
    (room : M.r S + card E D ≤ h) :
    h + 7*card E D ≤ 2*ys.length + 2*card E A := by
  let Y : Mask α := fun y => y ∈ ys
  have cnt (l : List α) : sizeOfMask allItems l ≤
      sizeOfMask S l + sizeOfMask A l + (sizeOfMask Y l + sizeOfMask D l) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons z zs ih =>
      have cov : A z ∨ S z ∨ D z ∨ Y z := by unfold Y; grind
      unfold sizeOfMask at *
      simp only [tally]
      grind
  have c : card E allItems ≤ card E S + card E A + (card E Y + card E D) := cnt _
  rw [size] at c
  exact scan _ _ _ _ _ _ _ pos c room (dense S)
    (Nat.add_le_add_right (endpoints E ys) _)

/-- Discard small positive gains before repeating. -/
theorem prune (t h g c : Rat) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (cost : 0 < g → h ≤ 2*c) (small : g ≤ t*h/4) :
    g - t*c ≤ -(t/2)*c := by
  have := Rat.mul_nonneg ht hc
  by_cases h : 0 < g
  · have := Rat.mul_le_mul_of_nonneg_left (cost h) ht
    grind
  grind

theorem retry (p gain cost t h : Rat) (hp : 0 < p)
    (win : t*cost/2 < gain) (bound : gain ≤ p*h) :
    t*(cost/p) < 2*h := by
  have := Rat.div_mul_cancel (a := cost) (show p ≠ 0 by grind)
  by_cases nope : 2*h ≤ t*(cost/p)
  case neg => grind
  have bad := Rat.mul_le_mul_of_nonneg_left nope (show 0 ≤ p by grind)
  have eq : p*(t*(cost/p)) = t*cost := by
    rw [show p*(t*(cost/p)) = t*((cost/p)*p) by grind, this]
  rw [eq] at bad
  grind

end
end LinearMatroid.WideCap
