import LinearMatroid.ShortWitness
import LinearMatroid.ExchangePacking

/-! A forced-bit certificate can discard every comparison that an
alternative order would have to reverse against the transcript. -/
namespace LinearMatroid.ResidualWitness
variable {α : Type}

theorem erased (ok : Mask α → Prop) (G : Mask α)
    (edge fixed : α → α → Prop)
    (reverses : Mask α → α → α → Prop)
    (sound : ∀ H, ok H → ∀ x y, fixed x y → ¬reverses H x y)
    (witness : ∀ H, ok H → ∀ x, ¬(G x ↔ H x) →
      ∃ y, edge x y ∧ reverses H x y ∧ ¬(G y ↔ H y))
    (known : Mask α) (x : α)
    (read : ∀ y, edge x y → ¬fixed x y → known y)
    (H : Mask α) (valid : ok H) (agree : ∀ y, known y → (G y ↔ H y)) :
    G x ↔ H x := by
  apply ShortWitness.forced ok G (fun a b => edge a b ∧ ¬fixed a b) _
    known x (fun y h => read y h.1 h.2) H valid agree
  intro J allowed a diff
  obtain ⟨b, e, rev, d⟩ := witness J allowed a diff
  exact ⟨b, ⟨e, fun h => sound J allowed a b h rev⟩, d⟩

/-- Charge good orders when the vertex is last among one certificate.
Use counts with a common denominator for the random permutations. -/
theorem reciprocal (orders last degree d cost : Nat)
    (symm : orders = (degree + 1) * last)
    (le : degree ≤ d) :
    orders * cost ≤ (d+1) * (last * cost) := by
  rw [symm, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)

end LinearMatroid.ResidualWitness
