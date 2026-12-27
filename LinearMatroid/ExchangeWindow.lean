import LinearMatroid.ParallelScores

/-! A true exchange remains connected in a two-sided window on any
reference basis. Connectivity is tested against all separating cuts. -/
namespace LinearMatroid.ExchangeWindow
open InversionMatch DotCells ParallelScores
variable {α : Type}

theorem connected (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p q : Order α) (b x : α) (e : fund M p x b) (lose : ¬win M p x)
    (c : Mask α) (cb : c b)
    (closed : ∀ z i, fund M q z i → p.pos b ≤ p.pos i → p.pos z ≤ p.pos x →
      (c i ↔ c z)) : c x := by
  obtain ⟨S,u,v,s⟩ := between M xs full p b x e lose
  have bx : p.pos b < p.pos x := v b (Or.inl rfl)
  have step (z i : α) (h : fund M q z i) (l : p.pos z ≤ p.pos x) :
      S i ∨ (c i ↔ c z) := by
    by_cases a : p.pos i < p.pos b
    · exact Or.inl (u i a)
    exact Or.inr (closed z i h (Nat.le_of_not_gt a) l)
  refine supportedCell xs full (canonical xs full M q) c S (x := b) (y := x)
    ?_ (.inr ?_) ?_ ?_
  · intro z h i g
    apply step z i g
    rcases h with hz|rfl
    · exact Nat.le_of_lt (v z (Or.inr hz))
    exact Nat.le_refl _
  · intro i h
    exact (step b i h (Nat.le_of_lt bx)).imp_right (fun k => k.mpr cb)
  · rw [s.2.1]; omega
  · rw [show add b (add x S) = add x (add b S) by funext i; simp [add,or_left_comm],
        s.2.2.1,s.2.2.2]
    omega

/-- A score level may use different connected cuts for each source.
Each cut must place the target's level inside the source's level. -/
theorem preserved (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p q out : Order α)
    (safe : ∀ b x, p.pos b < p.pos x → out.pos x < out.pos b →
      ∃ c : Mask α, c b ∧ ¬c x ∧ ∀ z i, fund M q z i →
        p.pos b ≤ p.pos i → p.pos z ≤ p.pos x → (c i ↔ c z)) :
    win M p = win M out := by
  have sub : Sub (win M out) (win M p) := by
    intro x w
    apply Classical.byContradiction
    intro no
    let C := canonical xs full M p
    have inc : Sub (fund M p x) (before out x) := by
      intro b e
      have ne : b ≠ x := fun h => no (h ▸ e.1)
      have pb : p.pos b ≠ p.pos x := fun h => ne (p.inj h)
      have ob : out.pos b ≠ out.pos x := fun h => ne (out.inj h)
      have := C.early x b e
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨c,cb,cx,t⟩ := safe b x (by omega) (by omega)
      exact cx (connected M xs full p q b x e no c cb t)
    exact Nat.not_lt_of_ge (C.span x) (Rank.smaller inc w)
  funext b
  refine propext ⟨?_,sub b⟩
  intro w
  apply Classical.byContradiction
  intro no
  obtain ⟨x,h,_⟩ := matching w no
  exact h.2.1.2 (sub x h.2.1.1)

end LinearMatroid.ExchangeWindow
