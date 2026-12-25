import LinearMatroid.ProbeStability

namespace LinearMatroid.PivotalGraph

/-- Among events of mass q on a unit interval, the one-sided
squared distance cost is minimised by the adjacent interval.
The caller supplies the integral comparison with the reference
interval and the cubic moment of that interval. -/
theorem moment (q mass ref cost base : Rat)
    (same : mass = ref) (integral : 3*base = q*q*q)
    (compare : 0 ≤ cost - base - q*q*(mass-ref)) :
    q*q*q ≤ 3*cost := by grind

/-- Pointwise integrand for the preceding comparison. -/
theorem nearest (q d : Rat) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (chosen : Bool) :
    0 ≤ (d*d-q*q)*((if chosen then (1:Rat) else 0) -
      (if d ≤ q then 1 else 0)) := by
  by_cases le : d ≤ q
  · have := Rat.mul_nonneg (show 0 ≤ q-d by grind) (show 0 ≤ q+d by grind)
    cases chosen <;> simp [le] <;> grind
  · have := Rat.mul_nonneg (show 0 ≤ d-q by grind) (show 0 ≤ q+d by grind)
    cases chosen <;> simp [le] <;> grind

structure Row where
  cuts : List Rat
  second : Rat
  margin : Rat

def cubes (xs : List Rat) := (xs.map (fun x => x*x*x)).sum

/-- Sum the directed cut moments over all rows of one binary split. -/
theorem split_price (rows : List Row) (gap : Rat)
    (row : ∀ r ∈ rows, cubes r.cuts ≤ 3*r.second ∧ r.second = 2*r.margin)
    (matched : (rows.map Row.margin).sum ≤ 2*gap) :
    (rows.map (fun r => cubes r.cuts)).sum ≤ 12*gap := by
  suffices (rows.map (fun r => cubes r.cuts)).sum ≤ 6*(rows.map Row.margin).sum by grind
  clear matched
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have := row r (by simp)
    specialize ih (fun s h => row s (by simp [h]))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- If one coordinate is pivotal but quickly stops being pivotal,
the unconditional span probability has to grow. The argument uses
the initial mixing rate and monotonicity of both conditional laws. -/
theorem jump (a p f g f' g' : Rat) (pos : 0 ≤ a)
    (rate : a/2 ≤ p ∧ a/2 ≤ 1-p)
    (up : f ≤ f' ∧ g ≤ g') (large : a ≤ g-f) (small : g'-f' ≤ a/2) :
    a*a/4 ≤ ((1-p)*f'+p*g') - ((1-p)*f+p*g) := by
  have := Rat.mul_nonneg (show 0 ≤ 1-p-a/2 by grind) (show 0 ≤ f'-f by grind)
  have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ g'-g by grind)
  have := Rat.mul_nonneg pos (show 0 ≤ f'-f-a/2 by grind)
  grind

/-- A unit uniform ending at the upper threshold supplies this
area lower bound even if the comparison level is below its support. -/
theorem area_bound (d : Rat) (lo : 0 ≤ d) (hi : d ≤ 2) :
    d*d ≤ 4*(if d ≤ 1 then d*d/2 else d-1/2) := by
  split
  · have := Rat.mul_nonneg lo lo
    grind
  · have := Rat.mul_nonneg lo (show 0 ≤ 2-d by grind)
    grind

/-- A matched winner's clipped threshold is t and its average is u.
Against a loser's average v, z bounds the conditional expected
positive excess of the winner's priority over v. -/
theorem exchange (t u v z : Rat) (ord : v ≤ u)
    (nonneg : 0 ≤ z)
    (area : v ≤ t → (t-v)*(t-v) ≤ 4*z)
    (bounded : u-v ≤ 2) :
    (u-v)*(u-v) ≤ 4*z + 4*max (u-t) 0 := by
  have hi : 0 ≤ max (u-t) 0 := by grind
  have lo : u-t ≤ max (u-t) 0 := by grind
  by_cases h : v ≤ t
  · specialize area h
    by_cases k : t ≤ u
    · have := Rat.mul_nonneg (show 0 ≤ u-t by grind) (show 0 ≤ 4-(u-v)-(t-v) by grind)
      grind
    · have := Rat.mul_nonneg (show 0 ≤ t-u by grind) (show 0 ≤ (u-v)+(t-v) by grind)
      grind
  · have := Rat.mul_nonneg (show 0 ≤ u-v by grind) (show 0 ≤ 2-(u-v) by grind)
    grind

end LinearMatroid.PivotalGraph

namespace LinearMatroid.PivotalGraph

/-- The common window starts uniformly on [-1,1]. The two endpoint
windows have joint length at least q, and lose at most h at the top.
The monotone span event costs another h in integrated probability. -/
theorem window (q h inside spoiled good chance : Rat)
    (pos : 0 ≤ h) (wide : 4*h ≤ q)
    (trim : q-h ≤ inside) (loss : spoiled ≤ h)
    (survive : inside-spoiled ≤ good)
    (draw : good*h*h ≤ 4*chance) :
    h*h*h*2 ≤ 4*chance := by
  have sq := Rat.mul_nonneg pos pos
  have := Rat.mul_nonneg sq (show 0 ≤ good-2*h by grind)
  grind

/-- A single freeze corrects a wrong outside bit and moves at most
one other bit, or leaves the answer unchanged. -/
theorem freeze_distance (before after fixed moved : Nat)
    (step : after + fixed ≤ before + moved) (one : moved ≤ fixed) :
    after ≤ before := by omega

/-- Price the best compatible basis, even if chosen with knowledge
of every synthetic priority. -/
theorem orientation_cost (m n h k gap : Rat)
    (count : 0 ≤ m) (pos : 0 ≤ h)
    (forced : m*h*h*h ≤ 2*k) (margin : k*k ≤ 4*n*gap) :
    (m*h*h*h)*(m*h*h*h) ≤ 16*n*gap := by
  have z := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg count pos) pos) pos
  have := Rat.mul_nonneg (show 0 ≤ 2*k-m*h*h*h by grind)
    (show 0 ≤ 2*k+m*h*h*h by grind)
  grind
end LinearMatroid.PivotalGraph
