import Std

/-! Nonroot components at a graphic shield. Each pair across two
components forces a known predecessor from one side at the other.
Use heights of certified chains rather than unknown component minima. -/
namespace LinearMatroid.ShieldChain

variable {α β : Type} (P : α → α → Prop) (A : β → α → Prop)

/-- The two possible ways to attach a request across nonroot components. -/
def cross := ∀ b d, b ≠ d → ∀ i j, A b i → A d j →
  (∃ z, A b z ∧ P z j) ∨ (∃ z, A d z ∧ P z i)

theorem injective (h : α → Nat) (up : ∀ i j, P i j → h i < h j)
    (m : β → α) (mem : ∀ b, A b (m b))
    (low : ∀ b z, A b z → h (m b) ≤ h z)
    (cuts : cross P A) :
    ∀ b d, h (m b) = h (m d) → b = d := by
  intro b d eq
  apply Classical.byContradiction; intro ne
  rcases cuts b d ne _ _ (mem b) (mem d) with ⟨z,a,p⟩|⟨z,a,p⟩
  · have := low b z a
    have := up _ _ p
    omega
  · have := low d z a
    have := up _ _ p
    omega

/-- Any chain-height colouring gives the lower bound on price. -/
theorem bound (h : α → Nat) (up : ∀ i j, P i j → h i < h j)
    (L : Nat) (cap : ∀ i, h i < L)
    (m : β → α) (mem : ∀ b, A b (m b))
    (low : ∀ b z, A b z → h (m b) ≤ h z)
    (cuts : cross P A) (bs : List β) (nd : bs.Nodup) :
    bs.length ≤ L := by
  let f := fun b => h (m b)
  have inj : ∀ b d, f b = f d → b = d := injective P A h up m mem low cuts
  have distinct : (bs.map f).Nodup := by
    induction bs with
    | nil => simp
    | cons b l ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      exact ⟨fun e => by
        obtain ⟨d,v,w⟩ := List.mem_map.mp e
        exact out ((inj d b w) ▸ v),ih tail⟩
  have sub : bs.map f ⊆ List.range L := by
    intro x e
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (cap _)

  simpa using distinct.length_le_of_subset sub

end LinearMatroid.ShieldChain
