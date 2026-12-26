import LinearMatroid.Freeze

/-! Certified local winners using the largest possible exterior.
Lists are expensive first. The context includes earlier local labels. -/
namespace LinearMatroid.InterfaceCorners
open Classical LocalOrder
noncomputable section
variable {α β : Type}

/-- A crossing implication between visible bits factors through a boundary bit.
Use the least joint optimum containing the source, and greatest avoiding
the target. Meet and glue would otherwise violate the implication. -/
theorem factor (ok : Mask α → Prop) (port : β → α) (x y : α)
    (lo hi : Mask α) (l : ok lo) (h : ok hi) (lx : lo x) (hy : ¬hi y)
    (least : ∀ z, ok z → z x → Sub lo z)
    (greatest : ∀ z, ok z → ¬z y → Sub z hi)
    (meet : ∀ u v, ok u → ok v → ok (fun i => u i ∧ v i))
    (glue : ∀ u v, ok u → ok v → (∀ b, u (port b) ↔ v (port b)) →
      u x → ¬v y → ∃ z, ok z ∧ z x ∧ ¬z y)
    (implies : ∀ z, ok z → z x → z y) :
    ∃ b, (∀ z, ok z → z x → z (port b)) ∧ (∀ z, ok z → z (port b) → z y) := by
  have diff : ∃ b, lo (port b) ∧ ¬hi (port b) := by
    apply byContradiction
    intro no
    have eq : ∀ b, lo (port b) ↔ (lo (port b) ∧ hi (port b)) := by
      intro b
      exact ⟨fun a => ⟨a,byContradiction fun c => no ⟨b,a,c⟩⟩,And.left⟩
    obtain ⟨z,hz,hx,ny⟩ := glue lo _ l (meet lo hi l h) eq lx (fun a => hy a.2)
    exact ny (implies z hz hx)
  obtain ⟨b,a,c⟩ := diff
  exact ⟨b,fun z hz hx => least z hz hx _ a,
    fun z hz hb => byContradiction fun ny => c (greatest z hz ny _ hb)⟩

/-- All actual predecessors lie in the enlarged context. -/
theorem safe (M : Rank α) (H S real : Mask α) (x : α) (t : List α)
    (high : Sub real (pool H S t)) (a : pick M H S x t) :
    M.r real < M.r (add x real) := Rank.smaller high a.2

/-- At the two tight endpoints the change in rank discrepancy is at most d. -/
theorem count (M J : Rank α) (H S : Mask α) (xs : List α)
    (k d : Nat) (tight : J.r (pool H S xs) = J.r H + k)
    (osc : M.r H + J.r (pool H S xs) ≤ M.r (pool H S xs) + J.r H + d) :
    k ≤ tally (pick M H S) xs + d := by
  have := LocalOrder.total M H S xs
  omega

theorem budget (n m r q marks d s : Nat)
    (orientation : n ≤ 2*r) (diff : r ≤ q+d)
    (bill : q ≤ marks+s*d) (small : 4*((s+1)*d) ≤ n)
    (remaining : m + marks = n) : 4*m ≤ 3*n := by
  rw [Nat.add_mul, Nat.one_mul] at small
  omega

end
end LinearMatroid.InterfaceCorners
