import LinearMatroid.TraceEdges

namespace LinearMatroid.HindsightSlack

/-- old and new are the expected ranks of a random tight set.
The other entries are the pairings of the original or updated
marginals with the old or new conditional incidence vector.
The old distribution is tested against the new marginals. -/
theorem step (old new baseOld baseNew nextOld nextNew cap drift residual : Rat)
    (prev : old - baseOld ≤ cap)
    (feasible : nextOld ≤ old)
    (motion : (nextNew - nextOld) - (baseNew - baseOld) ≤ drift)
    (tail : new - nextNew ≤ residual) :
    new - baseNew ≤ cap + drift + residual := by grind

/-- One binary transcript fork for the future covariance of a fixed test. -/
theorem fork (a p q u v x y : Rat)
    (mp : p = a*u + (1-a)*v) (mq : q = a*x + (1-a)*y) :
    a*u*x + (1-a)*v*y - p*q =
      a*(u-p)*(x-q) + (1-a)*(v-p)*(y-q) := by
  subst p
  subst q
  grind

/-- At each transition, expected drift costs b, and the covariance
remaining for a newly chosen test is bounded by b per future step. -/
inductive Path (b : Rat) : Nat → Rat → Rat → Prop where
  | done (v) : Path b 0 v v
  | more {d : Nat} {s t u : Rat} (step : t ≤ s + b + (d:Rat)*b)
      (later : Path b d t u) : Path b (d+1) s u

theorem triangle {b s u : Rat} {d : Nat} (h : Path b d s u) :
    2*(u-s) ≤ (d:Rat)*((d:Rat)+1)*b := by
  induction h with
  | done => simp; grind
  | more h _ ih => rw [Rat.natCast_add]; grind

/-- Close the self-referential estimate after absorbing the floor in S. -/
theorem close (S a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : S ≤ a ∨ (S-a)*(S-a) ≤ b*S) :
    S ≤ 2*a + 4*b := by
  by_cases ok : S ≤ 2*a + 4*b
  · exact ok
  have bad : 2*a + 4*b < S := by grind
  have hs : 0 < S := by grind
  have h1 := Rat.mul_pos (show 0 < S-2*a by grind) (show 0 < 3*S-2*a by grind)
  have h2 := Rat.mul_pos hs (show 0 < S-4*b by grind)
  grind

end LinearMatroid.HindsightSlack
