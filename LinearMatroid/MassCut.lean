import LinearMatroid.FractionalPools

/-! The quadratic budget for adaptive cuts. Lists store coordinates
of the old and new closest points and whether the cut uses them. -/
namespace LinearMatroid.MassCut

/-- Work in fractions of n. Scale all prices and costs by 1000. -/
theorem marked (a x k : Rat) (low : 140 ≤ a) (high : a ≤ 420)
    (size : 22 ≤ 100*x) (rank : k ≤ 140*x) :
    a-299 ≤ 2*(a*x-k) ∧ 30 ≤ 299*x-k := by
  have := Rat.mul_nonneg (show 0 ≤ a-140 by grind) (show 0 ≤ 100*x-22 by grind)
  grind

structure Coord where
  old : Rat
  new : Rat
  used : Bool

def total (f : Coord → Rat) (xs : List Coord) := (xs.map f).sum

def cost (a : Rat) (x : Rat) := (a-x)*(a-x)

private theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have m : 0 ≤ -x := by grind
  have := Rat.mul_nonneg m m
  grind

theorem expand (a g : Rat) (xs : List Coord) :
    2 * total (fun i => (i.old-a)*(i.new-i.old)) xs +
    2*g * total (fun i => if i.used then i.old-i.new else 0) xs ≤
    total (fun i => cost a i.new) xs - total (fun i => cost a i.old) xs +
    g*g * total (fun i => if i.used then 1 else 0) xs := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih =>
    simp only [total,List.map_cons,List.sum_cons,cost] at *
    by_cases h : i.used = true
    · have := square (i.new-i.old+g)
      simp only [h,ite_true]
      grind
    · have := square (i.new-i.old)
      simp only [h]
      grind

theorem signedProgress (a g : Rat) (xs : List Coord) (pos : 0 ≤ g)
    (proj : 0 ≤ total (fun i => (i.old-a)*(i.new-i.old)) xs)
    (gap : Rat)
    (cut : gap ≤ total (fun i => if i.used then i.old-i.new else 0) xs) :
    2*g*gap - g*g * total (fun i => if i.used then 1 else 0) xs ≤
    total (fun i => cost a i.new) xs - total (fun i => cost a i.old) xs := by
  have := expand a g xs
  have := Rat.mul_le_mul_of_nonneg_left cut pos
  grind

theorem progress (a g : Rat) (xs : List Coord) (pos : 0 ≤ g)
    (proj : 0 ≤ total (fun i => (i.old-a)*(i.new-i.old)) xs)
    (cut : g * total (fun i => if i.used then 1 else 0) xs ≤
      total (fun i => if i.used then i.old-i.new else 0) xs) :
    g*g * total (fun i => if i.used then 1 else 0) xs ≤
    total (fun i => cost a i.new) xs - total (fun i => cost a i.old) xs := by
  have := expand a g xs
  have := Rat.mul_le_mul_of_nonneg_left cut pos
  grind

end LinearMatroid.MassCut
