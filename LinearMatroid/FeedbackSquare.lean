import LinearMatroid.PilotSquare
import LinearMatroid.TiltPair

/-! FEEDBACK_SQUARE.md. Expectations on finite rational distributions. -/
namespace LinearMatroid.FeedbackSquare

/-- The conditional ticket boundary uses the extremal slice constant 17. -/
theorem slice (a b : Rat) (hb : 0 ≤ b) (ub : b ≤ 1) :
    306*a*(1-a) + 17*(a-b)*(a-b) ≤ 81 := by
  have := MaskBoundary.sq (17*a-9)
  have := MaskBoundary.sq (17*a-8)
  have := Rat.mul_nonneg hb (show 0 ≤ 1-b by grind)
  by_cases h : 2*a ≤ 1
  · have := Rat.mul_nonneg (show 0 ≤ 1-2*a by grind) (show 0 ≤ 1-b by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 2*a-1 by grind) hb
    grind

/-- Every off-coin channel has the same ticket rate. i is expected
inclusion and y is expected sampled surprise. -/
theorem charge (i y d v : Rat) :
    4 - 9*(i+d+(1-d)/9) - 4*v + 36*(y+(v-d)/9) =
    9*(1/3-i+4*y-4*d/3) := by grind

/-- When bare is off, inclusion is by ticket (1/9), or additionally
by a flag promotion (1/6 of the other 8/9). -/
theorem feedback (u v : Rat) (hu : 0 ≤ u) (mono : u ≤ v) (flag : Bool) :
    let r : Rat := if flag then 7/27 else 1/9
    let i := 1/4 + (3/4)*r
    let y := v/4 + (3/4)*r*u
    let d := (3/4)*u + v/4
    (if flag then 9*y-1 else 0) ≤ 9*(1/3-i+4*y-4*d/3) ∧ d ≤ 9*y := by
  intro r i y d
  have := TiltPair.addition (1/4) r u v (by grind) (by grind)
    (by unfold r; split <;> grind) mono
  cases flag <;> simp only [i,y,d,r,↓reduceIte,Bool.false_eq_true] at * <;> grind

/-- The hidden-ticket loss counts just the directed disagreements. -/
theorem ghost (d q f miss v x gain : Rat) (hf : 0 ≤ f)
    (split : d = q + miss) (flags : x = q+f)
    (score : 3*(q-v)-x ≤ gain) :
    2*(d-(miss+f))-3*v ≤ gain := by grind

theorem young (v s d : Rat) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (bound : 17*(v*v) ≤ 18*(s*d)) :
    378*v ≤ 1800*s + 64*d/3 := by
  have := Rat.mul_nonneg hs hd
  have := MaskBoundary.sq (1800*s-64*d/3)
  by_cases h : 378*v ≤ 1800*s + 64*d/3
  · exact h
  have := Rat.mul_pos (show 0 < 378*v-(1800*s+64*d/3) by grind)
    (show 0 < 378*v+(1800*s+64*d/3) by grind)
  grind

theorem mixture (n d s v u a b c : Rat) (hn : 0 ≤ n)
    (base : 9*s ≤ a) (down : 3*n/10 - 4*d/3 ≤ b)
    (up : 2*(d-u)-3*v ≤ c) (credit : 378*v ≤ 1800*s+64*d/3)
    (pilot : 10000*u ≤ 1573*n) :
    61*n/5 ≤ 200*a+173*b+126*c := by grind

theorem margin (n k pay : Rat) (hn : 0 ≤ n)
    (errors : 1000*k ≤ 157*n)
    (bill : 499*9*pay + 121*n/10 ≤ 499*(4*n+32*k)) :
    40000*pay+n ≤ 40000*n := by grind

end LinearMatroid.FeedbackSquare
