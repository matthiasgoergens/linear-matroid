import LinearMatroid.Cover

/-! Two exclusion masks suffice for a comparison to force one local win. -/
namespace LinearMatroid.FlatVotes
variable {α : Type}

def wins (M : Rank α) (S : Mask α) (lt : α → α → Prop) (x : α) :=
  let P := fun z => S z ∧ lt z x
  M.r P < M.r (add x P)

/-- The threshold can depend on the outsider. Only the relevant
predecessors must be covered, even if the mask contains other labels. -/
theorem force (M : Rank α) (Y J H : Mask α) (lt : α → α → Prop)
    (irr : ∀ a, ¬lt a a) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (x t : α) (gain : M.r H < M.r (add x H))
    (other : ∀ z, J z → z ≠ x → H z)
    (bound : ∀ z, Y z → lt z t → H z) (reply : lt x t) :
    wins M (fun z => Y z ∨ J z) lt x := by
  apply Rank.smaller _ gain
  intro z hz
  rcases hz with ⟨y | j, h⟩
  · exact bound z y (trans z x t h reply)
  · exact other z j (fun eq => irr x (eq ▸ h))

theorem vote (U V : Rank α) (Y J H K : Mask α) (lt : α → α → Prop)
    (irr : ∀ a, ¬lt a a) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (x t : α) (gain : U.r H < U.r (add x H))
    (back : V.r K < V.r (add x K))
    (other : ∀ z, J z → z ≠ x → H z ∧ K z)
    (lo : ∀ z, Y z → lt z t → H z) (hi : ∀ z, Y z → lt t z → K z)
    (reply : lt x t ∨ lt t x) :
    (lt x t ∧ wins U (fun z => Y z ∨ J z) lt x) ∨
    (lt t x ∧ wins V (fun z => Y z ∨ J z) (fun a b => lt b a) x) := by
  rcases reply with h | h
  · exact .inl ⟨h, force U Y J H lt irr trans x t gain
      (fun z j n => (other z j n).1) lo h⟩
  · exact .inr ⟨h, force V Y J K (fun a b => lt b a) irr
      (fun a b c f g => trans c b a g f) x t back
      (fun z j n => (other z j n).2) hi h⟩

end LinearMatroid.FlatVotes
