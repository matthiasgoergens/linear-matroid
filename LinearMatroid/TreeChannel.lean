import LinearMatroid.MaskBoundary

/-! TREE_CHANNEL.md. A posterior collision bound for tests whose
observations have a common envelope. All masses may be unnormalised. -/
namespace LinearMatroid.TreeChannel

structure Cell where
  mass : Rat
  bad : Rat
  cap : Rat
  overlap : Rat
  lo : 0 ≤ bad
  sub : bad ≤ mass
  nonneg : 0 ≤ cap
  pos : 0 ≤ overlap
  collision : mass * bad ≤ cap * overlap

theorem cell (x : Cell) (a b : Rat) :
    2*a*b*x.bad ≤ a*a*x.cap + b*b*x.overlap := by
  have := x.lo
  have := x.sub
  have := x.collision
  have := x.nonneg
  have := x.pos
  have := Rat.mul_nonneg x.lo (show 0 ≤ x.mass-x.bad by grind)
  have h : x.bad*x.bad ≤ x.cap*x.overlap := by grind
  have p := MaskBoundary.sq a
  have q := MaskBoundary.sq b
  have := Rat.mul_nonneg p x.nonneg
  have := Rat.mul_nonneg q x.pos
  have := Rat.mul_nonneg (Rat.mul_nonneg p q)
    (show 0 ≤ x.cap*x.overlap-x.bad*x.bad by grind)
  have := MaskBoundary.sq (a*a*x.cap-b*b*x.overlap)
  by_cases g : 2*a*b*x.bad ≤ a*a*x.cap+b*b*x.overlap
  · exact g
  have := Rat.mul_pos
    (show 0 < 2*a*b*x.bad-(a*a*x.cap+b*b*x.overlap) by grind)
    (show 0 < 2*a*b*x.bad+(a*a*x.cap+b*b*x.overlap) by grind)
  grind

theorem ledger (xs : List Cell) (a b : Rat) :
    2*a*b*(xs.map Cell.bad).sum ≤
    a*a*(xs.map Cell.cap).sum + b*b*(xs.map Cell.overlap).sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    have := cell x a b
    simp only [List.map_cons,List.sum_cons]
    grind

theorem replay (xs : List Cell) (pos : 0 < (xs.map Cell.cap).sum) :
    (xs.map Cell.bad).sum * (xs.map Cell.bad).sum ≤
    (xs.map Cell.cap).sum * (xs.map Cell.overlap).sum := by
  let B := (xs.map Cell.bad).sum
  let C := (xs.map Cell.cap).sum
  let D := (xs.map Cell.overlap).sum
  change B*B ≤ C*D
  change 0 < C at pos
  have g : 2*B*C*B ≤ B*B*C+C*C*D := ledger xs B C
  by_cases q : B*B ≤ C*D
  · exact q
  have := Rat.mul_pos (show 0 < C by grind) (show 0 < B*B-C*D by grind)
  grind

end LinearMatroid.TreeChannel
