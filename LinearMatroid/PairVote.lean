import Std

/-! A sign is +1 for a winner and -1 for a loser in cheap-first order.
Clear denominators in the projection inequality. -/
namespace LinearMatroid.PairVote

def total : List Int → Int
  | [] => 0
  | x :: xs => x + total xs

def area : List Int → Int
  | [] => 0
  | x :: xs => x * xs.length + area xs

def margin : List Int → Int
  | [] => 0
  | x :: xs => x * xs.length - total xs + margin xs

/-- Each possible pair contributes the earlier sign minus the later.
Area sums the signed balances of the proper prefixes. -/
theorem doubleCount (xs : List Int) :
    margin xs = 2 * area xs - ((xs.length : Int) - 1) * total xs := by
  induction xs with
  | nil => simp [total,area,margin]
  | cons x xs ih =>
    simp only [total,area,margin,List.length_cons,Int.natCast_add,Int.natCast_one,ih]
    grind

/-- At one coordinate, scaled score u and scaled fractional prediction v. -/
theorem coordinate (u v : Int) : 4 * (u*v - v*v) ≤ u*u := by
  have h : 0 ≤ (u-2*v)*(u-2*v) := by
    rcases Int.le_total 0 (u-2*v) with h|h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      grind
  grind

/-- Dot products at a common scale. First hypothesis is the projection
test against the true basis. Second follows by summing coordinate. -/
theorem round (vg ug uv vv uu : Int)
    (project : ug + vv ≤ vg + uv) (square : 4*(uv-vv) ≤ uu) :
    4*ug ≤ 4*vg + uu := by omega

/-- An exact count for the binary six-column example. A bit mask
represents the three binary coordinates of a column. -/
def insertions (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertions a xs).map (x :: ·)

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap (insertions x)

def columns := [1,2,4,1,3,6]

def greedy (span : List Nat) : List Nat → List Nat
  | [] => []
  | i :: xs =>
    let x := columns[i]!
    if x ∈ span then greedy span xs
    else i :: greedy (span ++ span.map (· ^^^ x)) xs

def sample := orders [0,1,2,3,4,5]
def overlap (xs : List Nat) := ((greedy [0] xs).filter (· < 3)).length

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem gadget :
    greedy [0] [0,1,2,3,4,5] = [0,1,2] ∧ greedy [0] [3,4,5] = [3,4,5] ∧
    sample.length = 720 ∧ (sample.map overlap).sum = 1068 := by decide +kernel

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let t := subsets xs; t ++ t.map (x :: ·)

def bases := (subsets [0,1,2,3,4,5]).filter fun l =>
  l.length == 3 && greedy [0] l == l

theorem uniformBases : bases.length = 13 ∧ (bases.map overlap).sum = 19 := by
  decide +kernel

end LinearMatroid.PairVote
