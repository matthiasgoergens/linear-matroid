import LinearMatroid.WitnessCut

/-! Trim the dearest predecessors and cheapest outsiders at one middle.
Only the final rectangle can introduce an artificial uncovered pair. -/
namespace LinearMatroid.TripleTrim
variable {α : Type} {X Z H L A K : Mask α} {w : α → Nat}

def rest (S T : Mask α) : Mask α := fun i => S i ∧ ¬ T i

def box (X Z H L : Mask α) (w : α → Nat) (x z : α) :=
  rest X H x ∧ rest Z L z ∧
  (∃ j, rest Z L j ∧ w j ≤ w x) ∧ (∃ i, rest X H i ∧ w z ≤ w i)

theorem split (x z : α) (hx : X x) (hz : Z z) (h : w z ≤ w x) :
    (H x ∧ w z ≤ w x) ∨ (L z ∧ w z ≤ w x) ∨ box X Z H L w x z := by
  by_cases p : H x
  · exact .inl ⟨p,h⟩
  by_cases q : L z
  · exact .inr (.inl ⟨q,h⟩)
  exact .inr (.inr ⟨⟨hx,p⟩,⟨hz,q⟩,⟨z,⟨hz,q⟩,h⟩,⟨x,⟨hx,p⟩,h⟩⟩)

/-- Each shore must pay for its entire trimmed list plus another label. -/
theorem overload
    (hi : ∀ i, H i → X i ∧ ∀ j, rest X H j → w j ≤ w i)
    (lo : ∀ j, L j → Z j ∧ ∀ i, rest Z L i → w j ≤ w i)
    (covered : ∀ i j, X i → Z j → w j ≤ w i → A i ∨ K j)
    {x z : α} (e : box X Z H L w x z) (a : ¬A x) (k : ¬K z) :
    Sub H A ∧ Sub L K ∧ (∃ i, rest X H i ∧ A i) ∧ (∃ j, rest Z L j ∧ K j) := by
  obtain ⟨hx,hz,⟨j,hj,r⟩,⟨i,hi',s⟩⟩ := e
  refine ⟨?_,?_,⟨i,hi',(covered i z hi'.1 hz.1 s).resolve_right k⟩,
    ⟨j,hj,(covered x j hx.1 hj.1 r).resolve_left a⟩⟩
  · intro u h
    obtain ⟨m,d⟩ := hi u h
    exact (covered u z m hz.1 (Nat.le_trans s (d i hi'))).resolve_right k
  · intro u h
    obtain ⟨m,d⟩ := lo u h
    exact (covered x u hx.1 m (Nat.le_trans (d j hj) r)).resolve_left a

end LinearMatroid.TripleTrim
