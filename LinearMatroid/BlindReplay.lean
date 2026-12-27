import LinearMatroid.HardSplits

/-! Arithmetic for choosing a near-record prior penalised by conditional
answer entropy. All entropy identities are inputs, as in HardSplits. -/
namespace LinearMatroid.BlindReplay

/-- The modified objective competes with a zero-defect record on the
same matroid. The defect is in comparisons. -/
theorem defect (gap fee h old n : Rat) (opt : gap + fee*h ≤ fee*old)
    (nn : 0 ≤ h) (pos : 0 ≤ fee) (bounded : old ≤ n) :
    gap ≤ fee*n := by
  have := Rat.mul_nonneg pos nn
  have := Rat.mul_nonneg pos (show 0 ≤ n-old by grind)
  grind

/-- An experiment cannot reduce conditional entropy by much. The
conditional costs and potentials are means over the experiment. -/
theorem price (D W D' W' R fee h h' C : Rat)
    (opt : D' - R*W' - fee*h' ≤ D - R*W - fee*h)
    (simulate : D ≤ C+D') (potential : W' ≤ W) (rate : 0 ≤ R) :
    fee*(h-h') ≤ C := by
  have := Rat.mul_nonneg rate (show 0 ≤ W-W' by grind)
  grind

/-- The conditional entropy change pays for removing the basis even
after an earlier experiment. -/
theorem replay (fee before afterPrep afterBoth blind aided C : Rat)
    (pos : 0 ≤ fee) (prep : afterPrep ≤ before)
    (chain : blind + afterBoth = aided + afterPrep)
    (paid : fee*(before-afterBoth) ≤ C) :
    fee*(blind-aided) ≤ C := by
  have := Rat.mul_nonneg pos (show 0 ≤ before-afterPrep by grind)
  have eq := congrArg (fun t => fee*t) chain
  grind

/-- Scaling a single defect through the uniform low-degree bound.
The final term is the cost of the additional row probes. -/
theorem low (L count scale eta n bill extra : Rat)
    (cap : L ≤ 2*scale*(35*(eta*n) + 2*bill))
    (probe : count ≤ L + extra) :
    count ≤ 70*scale*eta*n + 4*scale*bill + extra := by
  grind

end LinearMatroid.BlindReplay
