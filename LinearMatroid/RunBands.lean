import LinearMatroid.RunPrices

/-! A token may be billed for another interval's endpoint.
The band is fixed by the token, not by that other interval. -/
namespace LinearMatroid.RunBands

/-- Each billing crosses the fixed band t, possibly landing on t.
Subsequent bills start no higher than the preceding landing. -/
theorem twoBills (t : Nat) (bills : List (Nat × Nat))
    (nested : bills.Pairwise (fun a b => b.1 ≤ a.2))
    (cross : ∀ a ∈ bills, a.2 ≤ t ∧ t ≤ a.1 ∧ a.2 < a.1) :
    bills.length ≤ 2 := by
  match bills with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: rest =>
    have ab := (List.pairwise_cons.mp nested).1 b (by simp)
    have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp nested).2).1 c (by simp)
    have ha := cross a (by simp)
    have hb := cross b (by simp)
    have hc := cross c (by simp)
    omega

theorem crossing (height : Nat → Nat)
    (mono : ∀ a b, a ≤ b → height a ≤ height b)
    (w s d e : Nat) (fits : d ≤ w) (long : s ≤ d)
    (same : height e = height d) (drop : height s < height w) :
    height s ≤ height e ∧ height e ≤ height w ∧ height s < height w := by
  rw [same]
  exact ⟨mono _ _ long, mono _ _ fits, drop⟩

/-- Once the small side falls below the preceding threshold, the
iteration count strictly decreases. -/
theorem drops (height step : Nat → Nat)
    (mono : ∀ a b, a ≤ b → height a ≤ height b)
    (w s : Nat) (rule : height w = height (step w) + 1)
    (small : s ≤ step w) : height s < height w := by
  rw [rule]
  exact Nat.lt_succ_of_le (mono _ _ small)

/-- Costs on a small-side path decrease geometrically toward the root. -/
theorem doubles (l r w next : Nat) (inside : l+r+w ≤ next) :
    2 * min l r ≤ next := by omega

end LinearMatroid.RunBands
