import LinearMatroid.IdealMatching

/-! Geometry and accounting for partial opposite-shore pairings under a poset. -/
namespace LinearMatroid.IdealRivals
variable {α : Type}

/-- Paths in the graph on uncovered labels inside one score bucket. -/
inductive Path (D : α → α → Rat) (r : Rat) (x : α) : α → Prop
  | start : Path D r x x
  | step {y z} : Path D r x y → D y z < r → Path D r x z

/-- Every opposite-shore endpoint reachable from x must be near it.
A same-shore endpoint either has no opposite neighbour or shares all
its opposite neighbours with x. -/
theorem core (D : α → α → Rat) (side : α → Bool) (r : Rat) (pos : 0 < r)
    (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (gap : ∀ x y, side x ≠ side y → D x y < 4*r → D x y < r)
    (x y : α) (path : Path D r x y) :
    (side x ≠ side y → D x y < r) ∧
    (side x = side y → ∀ q, side x ≠ side q → D y q < r → D x q < r) := by
  induction path with
  | start => simp
  | @step y z _ yz ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · intro h
      by_cases e : side x = side y
      · exact b e z h yz
      apply gap x z h
      have := a e
      have := tri x y z
      grind
    · intro h q ne near
      by_cases e : side x = side y
      · apply b e q ne
        apply gap y q (by grind)
        have := tri y z q
        grind
      apply gap x q ne
      have := a e
      have := tri x y z
      have := tri x z q
      grind

/-- Nonexceptional close labels outside the core cannot bridge two
different components or cross from the attached part to the far part.
Distances a,b are to the nearest core points p,q. -/
theorem band (a b pq xy r u h : Rat)
    (tri : pq ≤ a+xy+b) (lip : b ≤ a+xy)
    (width : 2*u+h ≤ r) (near : a < u) (short : xy < h)
    (outside : b < u ∨ u+h ≤ b) :
    b < u ∧ pq < r := by grind

/-- H = L/w' where w' is the band thickness, and the bucket width
is 1/(4H). All errors are measured in missed winners. -/
theorem count (d cover loss K band move slack : Rat)
    (localPairs : d ≤ cover+loss)
    (total : loss ≤ move+4*K)
    (grid : move ≤ 4*slack)
    (cut : K ≤ band+slack+K/2) :
    d ≤ cover + 8*band + 12*slack := by grind

theorem enough (d cover band slack m : Rat)
    (account : d ≤ cover + 8*band + 12*slack)
    (few : 16*band ≤ d-m+1) (small : 48*slack ≤ d-m+1)
    (miss : cover ≤ m-1) (size : m ≤ d) : False := by grind

end LinearMatroid.IdealRivals
