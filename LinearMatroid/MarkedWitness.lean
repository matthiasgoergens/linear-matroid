import LinearMatroid.WitnessWindow

/-! Keep score witnesses even when the corresponding prediction is discarded. -/
namespace LinearMatroid.MarkedWitness
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation WitnessCut WitnessWindow
noncomputable section
variable {α : Type}

/-- A marked row supplies a score unconditionally. -/
def seed (M : Rank α) (p : Order α) (pin : Mask α) (r : α → Nat)
    (cut : Nat) : Mask α := fun z => win M p z ∧ (pin z ∨ r z < cut)

def predict (l r : α → Nat) (t cut : Nat) : Mask α := fun x => l x < t ∧ r x < cut

/-- With T rounds and slack d use thresholds t and T-d+1-t.
Each error must reach an overflow or an outsider with more than d votes. -/
theorem certificate {M : Rank α} {q : Order α} {P F : α → α → Prop}
    (p : Order α) (hp : respects F p) (hq : respects P q)
    (sub : ∀ x y, P x y → F x y)
    (fixed : ∀ t, respects F t → ∀ x, win M t x ↔ win M p x)
    (b : α → Order α) (hb : ∀ z, respects F (b z)) (m : Nat)
    (bound : ∀ z v, (b z).pos v < m)
    (xs ys : List α) (nd : xs.Nodup) (outs : ∀ y, ¬win M p y → y ∈ ys)
    (pin overflow : Mask α) (short : α → α → Prop)
    (shorten : ∀ y z, ¬win M p y → ¬overflow y → win M p z → F z y →
      q.pos y < q.pos z →
      (∀ v, win M p v → pin v → F v y → q.pos v ≤ q.pos z) → short y z)
    (l r h : α → Nat) (T d t cut : Nat) (split : t + cut + d = T + 1)
    (bill : ∀ x y z, win M p x → ¬win M p y → win M p z →
      short y z → q.pos y < q.pos x → window M P F b x y z →
      T ≤ l x + (if pin z then 0 else r z) + h y)
    {s : α → Nat} {a : α → α}
    (scores : Scores F q (seed M p pin r cut) s a) :
    count xs (fun x => predict l r t cut x ∧ ExchangeSaturation.extra M p q x) ≤
      count ys (fun y => overflow y ∨ d < h y) := by
  obtain ⟨D,e,i,g⟩ := localise p hp hq sub fixed b hb m bound scores
  refine injectCount (fun x y => predict l r t cut x ∧ D x y) _ _ xs ys nd ?_
    (fun _ _ _ u v => i _ _ _ u.2 v.2) ?_
  · intro x u
    obtain ⟨y,w⟩ := e x ⟨u.2.1,Or.inr u.1.2⟩ u.2
    exact ⟨y,u.1,w⟩
  · intro x y a'
    obtain ⟨_,ex,no,v,z,⟨w,u⟩,f,le,win',top⟩ := g _ _ a'.2
    refine ⟨outs _ no,?_⟩
    by_cases o : overflow y
    · exact Or.inl o
    have hit := shorten y z no o w f (Nat.lt_of_lt_of_le v le)
      (fun j hj pj fj => top j ⟨hj,Or.inl pj⟩ fj)
    have pay := bill x y z ex.1 no w hit v win'
    have left := a'.1.1
    have right := a'.1.2
    apply Or.inr
    split at pay
    · omega
    · cases u <;> first | contradiction | omega

end
end LinearMatroid.MarkedWitness
