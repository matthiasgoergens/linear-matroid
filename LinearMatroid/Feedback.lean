import Std

/-! Two probability laws for checking a forecast, then the accounting
for adaptive, possibly overlapping exact requests. -/
namespace LinearMatroid.Feedback

/-- Credit is shifted by six. h is a multiplicative upper bound on risk.
The first expectation uses posterior transitions, the second uses a
fixed input on which the selected mask has at most 11% errors. -/
inductive Check : Rat → Rat → Rat → Rat → Prop
  | fail {w h} (low : 0 ≤ w) (covers : 1 ≤ h) : Check w h 0 1
  | useMask {w h} (low : 0 ≤ w) (pos : 0 ≤ h) : Check w h 0 0
  | ask {w h l r u v p q : Rat} (live : 7 ≤ w) (pos : 0 ≤ h)
      (p0 : 9/64 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 11/100)
      (yes : Check (w+1) (49/50*h) l u)
      (no : Check (w-7) (29/25*h) r v) :
      Check w h (1+(1-p)*l+p*r) ((1-q)*u+q*v)

theorem control {w h steps risk} (t : Check w h steps risk) :
    steps ≤ 8*w ∧ risk ≤ h := by
  induction t with
  | fail => grind
  | useMask => grind
  | @ask w h l r u v p q live pos p0 p1 q0 q1 yes no ih jh =>
    have a := Rat.mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 1-p by grind)
    have b := Rat.mul_le_mul_of_nonneg_left jh.1 (show 0 ≤ p by grind)
    have c := Rat.mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 1-q by grind)
    have d := Rat.mul_le_mul_of_nonneg_left jh.2 q0
    have e := Rat.mul_le_mul_of_nonneg_left q1 pos
    grind

theorem start {steps risk} (t : Check 46 ((49/50)^40) steps risk) :
    steps ≤ 368 ∧ risk < 1/2 ∧ (50/49 : Rat)^7 ≤ 29/25 := by
  have := control t
  have : (49/50 : Rat)^40 < 1/2 := by decide +kernel
  refine ⟨?_,?_,by decide +kernel⟩ <;> grind

/-- Quantities are mass weighted. Thinned repair is needed only on
accepted requests. A sorted timeout also counts as accepted, at zero
recursive volume. -/
theorem rebate {volume hits selected accepted errors repair : Rat}
    (pick : 3*hits ≤ 4*selected) (power : selected ≤ 2*accepted)
    (posterior : 64*errors ≤ 9*accepted)
    (thin : 9*repair ≤ 4*accepted + 32*errors) :
    volume - accepted + repair ≤ volume - hits/48 := by
  grind

/-- A finite tree of request and chance nodes. Branch probabilities are
absorbed into all charges, so branches add, even with different queries
at every node. -/
inductive Bill : Rat → Rat → Rat → Prop
  | stop : Bill 0 0 0
  | branch {x y z a b c} : Bill x y z → Bill a b c → Bill (x+a) (y+b) (z+c)
  | request {x y z v h s t e r : Rat}
      (pick : 3*h ≤ 4*s) (power : s ≤ 2*t) (posterior : 64*e ≤ 9*t)
      (thin : 9*r ≤ 4*t+32*e) (rest : Bill x y z) :
      Bill (v+x) (h+y) (v-t+r+z)

theorem total {v h p} (t : Bill v h p) : p ≤ v - h/48 := by
  induction t with
  | stop => decide +kernel
  | branch => grind
  | @request x y z v h s t e r pick power posterior thin rest ih =>
    have := rebate (volume := v) pick power posterior thin
    grind

theorem record {n v h p repair rate overhead : Rat} (t : Bill v h p)
    (nonneg : 0 ≤ rate) (hard : n*rate ≤ overhead + (p+repair)*rate) :
    (n - v + h/48 - repair)*rate ≤ overhead := by
  have := Rat.mul_le_mul_of_nonneg_right (total t) nonneg
  grind

end LinearMatroid.Feedback
