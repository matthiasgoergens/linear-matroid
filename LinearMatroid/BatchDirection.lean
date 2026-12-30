import LinearMatroid.BatchReplay

/-! Directional replay at one price threshold. Moving cheaper
labels from the contraction into the sample preserves suffix picks. -/
namespace LinearMatroid.BatchDirection
open LocalTimes PairCert PrefixRebuild LocalOrder
variable {α : Type} {M : Rank α} {C D S T H K : Mask α}

/-- Applies to the full greedy test and the sampled greedy test. -/
theorem suffix (x : α) (tail : List α) (cheap : ∀ z, D z → z ∈ tail)
    (outside : ¬ D x) :
    pick M (fun z => C z ∨ D z) S x tail ↔
      pick M C (fun z => S z ∨ D z) x tail := by
  have eq : pool (fun z => C z ∨ D z) S tail =
      pool C (fun z => S z ∨ D z) tail := by
    funext z
    simp only [pool,seen]
    grind
  simp [pick,eq,outside]

/-- K contains the sampled outsider picks in the replay. Its
cheap picks span D with the cheap rows, and its dear picks agree
with H. The corresponding covers at this cut coincide. -/
theorem cut (E : Ground α) {y : α}
    (forward : ∀ z, D z ∨ H z → spans M (fun x => C x ∨ T x ∨ K x) z)
    (back : ∀ z, K z → spans M (fun x => C x ∨ T x ∨ D x ∨ H x) z) :
    spans M (fun x => C x ∨ T x ∨ D x ∨ H x) y ↔
      spans M (fun x => C x ∨ T x ∨ K x) y := by
  constructor
  · intro h
    apply through E.xs E.full h
    rintro z (a|a|a)
    · exact TreeSpans.flat E.xs E.full (fun _ u => u) (.inl a) rfl
    · exact TreeSpans.flat E.xs E.full (fun _ u => u) (.inr (.inl a)) rfl
    exact forward z a
  intro h
  apply through E.xs E.full h
  rintro z (a|a|a)
  · exact TreeSpans.flat E.xs E.full (fun _ u => u) (.inl a) rfl
  · exact TreeSpans.flat E.xs E.full (fun _ u => u) (.inr (.inl a)) rfl
  exact back z a

/-- The two local budgets for a coin whose value is observable
only when its omitted version fails a test. -/
theorem gated (p h bad fail : Rat) (hh : 0 ≤ h)
    (gate : p*bad ≤ fail) :
    p*(h*bad) ≤ h*fail := by
  have := Rat.mul_nonneg hh (show 0 ≤ fail - p*bad by grind)
  grind

end LinearMatroid.BatchDirection
