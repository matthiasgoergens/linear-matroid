import LinearMatroid.LocalOrder
import LinearMatroid.StopGame

namespace LinearMatroid.CleanPosterior
open LocalOrder

/-- At a reached leaf, replacing the leaf by any continuation keeps the
old reports. Express the two payoffs with their common prefix separated. -/
theorem terminal (mass base old extra : Rat) (pos : 0 < mass)
    (optimal : base + mass * (old + extra) ≤ base + mass * old) :
    extra ≤ 0 := by
  by_cases h : extra ≤ 0
  · exact h
  have := Rat.mul_pos pos (show 0 < extra by grind)
  grind

/-- Costs already divided by the record rate. A live report may use either
extreme answer, so charge the width only once for the whole report. -/
theorem cleanup (prep cost width q err actual : Rat)
    (p : 0 ≤ prep) (w : 0 ≤ width) (c : 0 ≤ cost) (e : 0 ≤ err)
    (diff : actual ≤ err + width)
    (record : 1735 * q ≤ 10000 * (prep + cost) + 20010 * actual)
    (opt : 12 * cost + 24 * err ≤ q) :
    12 * cost ≤ q ∧ q ≤ 12 * prep + 25 * width := by
  grind

/-- One adaptive fixing step. Compare the full decoded masks before and
after the step, counting both the newly fixed errors and the spill. -/
theorem step (old added spill next : Nat)
    (change : next ≤ old + added + spill) (safe : spill ≤ added) :
    next ≤ old + 2 * added := by omega

/-- Reward the decrease in variance as well as fixed labels. Costs
are divided by the record rate. The initial variance is measured after
preparation, on live labels with the omissions deleted. -/
theorem forced (prep cost width q err actual drop : Rat)
    (p : 0 ≤ prep) (w : 0 ≤ width) (c : 0 ≤ cost) (e : 0 ≤ err)
    (diff : actual ≤ 2 * err + width)
    (record : 1735 * q ≤ 10000 * (prep + cost) + 20010 * actual)
    (variance : drop ≤ 1000 * (prep + cost) + 2 * width + 2 * err)
    (opt : 12 * cost + 48 * err ≤ q + drop / 1000) :
    q + cost + err ≤ 32 * (prep + width) := by grind

variable {α : Type}

/-- Any intermediate predecessor mask, including an arbitrary choice of
omitted predecessors, is bracketed by the two live tests. -/
theorem bracket (M : Rank α) (A S : Mask α) (x : α) (t : List α)
    (hx : A x) (lo : ∀ y, seen A t y → S y)
    (hi : ∀ y, S y → pool (fun z => ¬ A z) A t y) :
    (lower M A x t → M.r S < M.r (add x S)) ∧
    (M.r S < M.r (add x S) → upper M A x t) :=
  ⟨fun h => Rank.smaller hi h.2, fun h => ⟨hx, Rank.smaller lo h⟩⟩

/-- Rejecting x in a restriction with only earlier live labels and any
omitted labels contracted certifies rejection in the lower answer. -/
theorem reject (M : Rank α) (A C X : Mask α) (x : α) (t : List α)
    (hx : X x) (before : ∀ y, C y → A y → y ∈ t)
    (no : ¬ pick M C X x t) : ¬ lower M A x t := by
  intro h
  apply no
  refine ⟨hx, Rank.smaller ?_ h.2⟩
  intro y hy
  by_cases ha : A y
  · exact Or.inr ⟨hy.elim (fun u => before y u ha) (fun u => u.1), ha⟩
  · exact Or.inl ha

end LinearMatroid.CleanPosterior
