import Std

/-! A perturbation that works in both directions descends through
a lattice projection at complementary optimal fibres. -/
namespace LinearMatroid.FlatRigidity

variable {L D : Type}

structure Lift (L D : Type) where
  meet : L → L → L
  join : L → L → L
  inf : D → D → D
  sup : D → D → D
  π : L → D
  infMap : ∀ x y, π (meet x y) = inf (π x) (π y)
  supMap : ∀ x y, π (join x y) = sup (π x) (π y)
  cost : L → Rat
  price : D → Rat
  lower : ∀ x, price (π x) ≤ cost x
  dir : L → Rat
  plus : ∀ x y, cost (meet x y) + cost (join x y) +
    (dir (meet x y) + dir (join x y)) ≤ cost x + cost y + (dir x + dir y)
  minus : ∀ x y, cost (meet x y) + cost (join x y) -
    (dir (meet x y) + dir (join x y)) ≤ cost x + cost y - (dir x + dir y)

namespace Lift
variable (A : Lift L D)

def Opt (x : L) := A.cost x = A.price (A.π x)

def Tight (a b : D) := A.price (A.inf a b) + A.price (A.sup a b) =
    A.price a + A.price b

theorem uncross (x y : L) (hx : A.Opt x) (hy : A.Opt y)
    (pair : A.Tight (A.π x) (A.π y)) :
    A.Opt (A.meet x y) ∧ A.Opt (A.join x y) ∧
    A.dir (A.meet x y) + A.dir (A.join x y) = A.dir x + A.dir y := by
  have u := A.lower (A.meet x y)
  have v := A.lower (A.join x y)
  have p := A.plus x y
  have m := A.minus x y
  unfold Opt at *
  unfold Tight at pair
  rw [← A.infMap, ← A.supMap] at pair
  grind

/-- Work inside the interval with unique bottom and top optima.
Any common complementary fibre provides the same equation twice. -/
theorem constant (x x' y : L) (hx : A.Opt x) (hx' : A.Opt x') (hy : A.Opt y)
    (same : A.π x' = A.π x) (pair : A.Tight (A.π x) (A.π y))
    (lo : ∀ a b, A.Opt a → A.Opt b → A.π a = A.inf (A.π x) (A.π y) →
      A.π b = A.inf (A.π x) (A.π y) → a = b)
    (hi : ∀ a b, A.Opt a → A.Opt b → A.π a = A.sup (A.π x) (A.π y) →
      A.π b = A.sup (A.π x) (A.π y) → a = b) :
    A.dir x = A.dir x' := by
  obtain ⟨a,b,c⟩ := A.uncross x y hx hy pair
  obtain ⟨d,e,f⟩ := A.uncross x' y hx' hy (by rw [same]; exact pair)
  have s := lo _ _ a d (A.infMap x y) (by rw [A.infMap, same])
  have t := hi _ _ b e (A.supMap x y) (by rw [A.supMap, same])
  rw [s,t,f] at c
  grind

end Lift

/-- If a corner has an even price difference on a
unit step, then the directional part on that step is an odd integer. -/
theorem odd (s : Rat) (a : Int) (plus : 1+s = 2*(a : Rat)) :
    s = 2*(a : Rat) - 1 := by grind

end LinearMatroid.FlatRigidity
