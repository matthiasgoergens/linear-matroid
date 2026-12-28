import LinearMatroid.RivalRecursion

/-! Accounting for tests returning several overlapping trees per draw. -/
namespace LinearMatroid.OverlapScopes

/-- Compare the best offer in a fresh collection against the best
of all old collections. At most one collection wins strictly in
the leave-one-out experiment, regardless of multiplicities. -/
theorem best {ι : Type} (offer : ι → Nat)
    (i j : ι)
    (hi : ∀ z, z ≠ i → offer i < offer z)
    (hj : ∀ z, z ≠ j → offer j < offer z) : i = j := by
  apply Classical.byContradiction
  intro h
  have := hi j (Ne.symm h)
  have := hj i h
  omega

/-- Count each scored request only once in a draw. An arbitrary
witness tree is enough, even if the request occurs many times. -/
theorem pay {T : Type} (witness close left right : T → Prop)
    (globalLeft globalRight : Prop)
    (survival : ∀ i, witness i → ¬ globalLeft → ¬ globalRight →
      ¬ left i → ¬ right i → close i)
    (seen : ∃ i, witness i) :
    (∃ i, close i) ∨ globalLeft ∨ globalRight ∨
      (∃ i, left i) ∨ (∃ i, right i) := by
  obtain ⟨i,hi⟩ := seen
  by_cases a : globalLeft
  · exact .inr (.inl a)
  by_cases b : globalRight
  · exact .inr (.inr (.inl b))
  by_cases c : left i
  · exact .inr (.inr (.inr (.inl ⟨i,c⟩)))
  by_cases d : right i
  · exact .inr (.inr (.inr (.inr ⟨i,d⟩)))
  exact .inl ⟨i,survival i hi a b c d⟩

/-- Scale the sample down by f and probe f times more deeply.
The extra depth cancels in the cost and in the scaled exceptions. -/
theorem sparse (f depth probes samples labels bad bits : Nat)
    (hd : 0 < depth)
    (budget : f * samples ≤ labels)
    (cost : probes ≤ samples * (f * depth))
    (boost : bad * (f * depth) ≤ bits) :
    probes ≤ labels * depth ∧ f * bad ≤ bits / depth := by
  constructor
  · apply Nat.le_trans cost
    rw [← Nat.mul_assoc, Nat.mul_comm samples f]
    exact Nat.mul_le_mul_right _ budget
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [← Nat.mul_assoc, Nat.mul_comm bad f] at boost
    exact boost

end LinearMatroid.OverlapScopes
