import LinearMatroid.SparseDeletion

namespace LinearMatroid.StarOdds
open SparseDeletion

def a : Rat := 91/200

private theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem cubic (x : Rat) (hi : x ≤ 1) :
    200*x*(1-x)*(3-x) ≤ 91*(x*x*(3-x)+3*(1-x)*(1-x)) := by
  have := square (73*(x-1/2)-1)
  have := Rat.mul_nonneg (show 0 ≤ 909 + 1/2 - 291*(x-1/2) - 5329/8 by grind)
    (square (x-1/2))
  grind

theorem third (x : Rat) (_lo : 0 ≤ x) (hi : x ≤ 1) :
    odds 1 (x/3) a * (3-x) = a*x := by
  have e : a*(x/3)/(1-x/3)*(1-x/3) = a*(x/3) := Rat.div_mul_cancel (by grind)
  have h : a*(x/3)/(1-x/3) < 1 := by
    apply Classical.byContradiction
    intro no
    have := Rat.mul_nonneg (show 0 ≤ a*(x/3)/(1-x/3)-1 by grind)
      (show 0 ≤ 1-x/3 by grind)
    unfold a at *
    grind
  unfold odds
  grind

theorem column (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) :
    let l := odds 1 x a
    let m := odds 1 (x/3) a
    1-l ≤ (1+a-l+m)*(1-x) := by
  have ha : 0 ≤ a := by unfold a; grind
  have hl := range 1 x a lo ha
  have hm := range 1 (x/3) a (by grind) ha
  dsimp only
  by_cases h : odds 1 x a < 1
  · have e := uncapped 1 x a h
    have f := third x lo hi
    have p := cubic x hi
    apply Classical.byContradiction
    intro no
    have := Rat.mul_pos (show 0 < 1-odds 1 x a -
        (1+a-odds 1 x a+odds 1 (x/3) a)*(1-x) by grind)
      (Rat.mul_pos (show 0 < 1-x by grind) (show 0 < 3-x by grind))
    have u := congrArg (fun z => z*x*(3-x)) e.2
    have v := congrArg (fun z => z*(1-x)*(1-x)) f
    unfold a at *
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1+a-odds 1 x a+odds 1 (x/3) a by grind)
      (show 0 ≤ 1-x by grind)
    grind

theorem exempt (x s i j k : Rat) (hi : 3*s ≤ x)
    (pi : i < s) (pj : j < s) (pk : k < s) : i+j+k+(1-x) < 1 := by grind

theorem coordinate (p fee z x tau b : Rat)
    (cost : p ≤ (1+a-fee)*(1-x)) (norm : z = (1-tau)*(1-x))
    (small : tau ≤ 1) (slack : 0 ≤ tau) (prob : p ≤ 1) :
    p+fee*b ≤ (1+a)*b + (1+a-fee)*(z-b) + tau := by
  rw [norm]
  have := Rat.mul_nonneg slack (show 0 ≤ 1-p by grind)
  have := Rat.mul_nonneg (show 0 ≤ 1-tau by grind) (show 0 ≤ (1+a-fee)*(1-x)-p by grind)
  grind

end LinearMatroid.StarOdds
