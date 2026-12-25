import Std

namespace LinearMatroid.GrowingBalls

/-- A block keeps its good members and can count one arrival per
old member. The new cap is twice the old cap. -/
theorem doubled (cap old bad arrivals : Nat) (h : old ≤ cap) :
    old + min old arrivals ≤ min (2*cap) (old-bad+arrivals) + bad := by
  omega

/-- Separation forces a losing outside endpoint into the expanded
ball. Distances have already been bounded by triangle inequalities. -/
theorem arrive (M r vx drift gap : Rat) (hm : 0 ≤ M)
    (h : vx ≤ r+M+drift+gap) (hd : drift ≤ M) (hg : gap ≤ M) :
    vx ≤ r+4*M := by grind

/-- A cross sum can use either side's row estimate. -/
theorem cap_loss (a b weight loss : Rat)
    (inside : loss ≤ a*weight) (outside : loss ≤ b*weight) :
    loss ≤ min a b * weight := by
  change loss ≤ (if a ≤ b then a else b)*weight
  split <;> assumption

/-- The two possible outcomes of averaging, with population growth
expressed before dividing by the positive normalization. -/
theorem alternatives (p next bad arrivals budget : Rat)
    (keep : p + arrivals ≤ next + bad) (few : bad ≤ budget) :
    bad + arrivals ≤ 3*budget ∨ p + budget < next := by grind

/-- Finite averaging version of choosing a representation. Each
pair contains probability-weighted population and normalization. -/
theorem select_ratio (xs : List (Rat × Rat)) (target : Rat)
    (growth : target * (xs.map Prod.snd).sum < (xs.map Prod.fst).sum) :
    ∃ x ∈ xs, target*x.2 < x.1 := by
  induction xs with
  | nil => simp at growth
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at growth
    by_cases h : target*x.2 < x.1
    · exact ⟨x, by simp, h⟩
    obtain ⟨y,hy,hy'⟩ := ih (by grind)
    exact ⟨y, by simp [hy], hy'⟩

/-- Extra mask reveals cost at most one bit per prediction.
After five discards each costing T/8, the prediction count still
pays a constant fraction of the initial entropy. -/
theorem entropy (T revealed kept u C : Rat)
    (chain : T ≤ revealed+u) (discard : 8*(revealed-kept) ≤ 5*T)
    (predict : kept ≤ C*u) :
    3*T ≤ 8*(C+1)*u := by grind

end LinearMatroid.GrowingBalls
