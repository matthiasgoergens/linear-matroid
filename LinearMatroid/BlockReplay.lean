import LinearMatroid.PacketReplay

/-! Protecting shared witnesses for overlapping cutoff rules. -/
namespace LinearMatroid.BlockReplay
open PacketSplice SwapComponents
variable {α β : Type}

/-- One comparison against the least threatened donor time protects
all of them. The other targets may have different minima. -/
theorem protect {p : α → α → Prop} (w t gate : α → Nat)
    (targets : List α) (selected : α → Prop)
    (pass : ∀ x ∈ targets, w x ≤ gate x)
    (least : ∀ x ∈ targets, ∀ y, selected y → x = y ∨ p x y → gate x ≤ t y)
    (y : α) (hy : selected y) :
    liftTime p w t targets y = t y := by
  apply Nat.le_antisymm _ (bounds p w t targets y).1
  apply upper _ _ _ _ _ _ (Nat.le_refl _)
  exact fun x hx rel => Nat.le_trans (pass x hx) (least x hx y hy rel)

/-- The same raised order works for the entire list of targets, even
when a target occurs in many blocks. -/
theorem shared {M : Rank α} {p : α → α → Prop} {n : Nat}
    {id w t : α → Nat} (cap : ∀ z, id z < n)
    (actual : valid p w) (high : ∀ z, t z ≤ w z)
    (targets : List α) (x y : α) (mem : x ∈ targets)
    (safe : liftTime p w t targets y = t y)
    (sep : w x < t y) (lost : ¬win M w x) (won : win M (key n id t) y) :
    let k := key n id (liftTime p w t targets)
    k x < k y ∧ ¬win M k x ∧ win M k y := by
  have hi (z : α) : liftTime p w t targets z ≤ w z := by
    apply upper _ _ _ _ _ _ (high z)
    intro a _ e
    exact e.elim (fun h => Nat.le_of_eq (congrArg w h)) (fun h => Nat.le_of_lt (actual.2 _ _ h))
  exact simultaneous cap (fun z => (bounds p w t targets z).1) hi x y
    (Nat.le_antisymm (hi x) ((bounds p w t targets x).2 x mem (.inl rfl)))
    safe sep lost won

/-- Either the target is misclassified, or a later winning donor
in one of the target's blocks is misclassified. -/
theorem blame (incident pass : β → α → Prop) (wins : α → Prop)
    (x : α)
    (donor : ∀ i, incident i x → ∃ y, incident i y ∧ wins y ∧ (pass i y → pass i x)) :
    (∀ i, incident i x → pass i x) ∨
    ∃ i y, incident i x ∧ incident i y ∧ wins y ∧ ¬pass i y := by
  by_cases h : ∀ i, incident i x → pass i x
  · exact Or.inl h
  right
  apply Classical.byContradiction
  intro no
  apply h
  intro i hi
  obtain ⟨y,hy,win,pref⟩ := donor i hi
  exact pref (Classical.byContradiction (fun bad => no ⟨i,y,hi,hy,win,bad⟩))

/-- A queue fed in chunk order. Available positions serve old
requests before the new requests join. -/
theorem queue {backlog size limit : Nat}
    (prev : backlog ≤ limit) (small : size ≤ limit) :
    backlog - size + size ≤ limit := by omega

end LinearMatroid.BlockReplay

namespace LinearMatroid.BlockReplay

/-- Sum the scaled active work over the horizon. The error term
is geometric in the scale and the block term pays once per step. -/
def volume (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => volume u i + u i

theorem bill (u : Nat → Nat) (g e : Nat)
    (step : ∀ i, 2*u (i+1) ≤ u i + g + 2^i*e)
    (i : Nat) : volume u i + 2*u i + e ≤ 2*u 0 + i*g + 2^i*e := by
  induction i with
  | zero => simp [volume]
  | succ i ih =>
    have h := step i
    rw [volume, Nat.succ_mul i g, Nat.pow_succ, Nat.mul_assoc _ 2 e,
      Nat.mul_comm 2 e, ← Nat.mul_assoc _ e]
    omega
end LinearMatroid.BlockReplay
