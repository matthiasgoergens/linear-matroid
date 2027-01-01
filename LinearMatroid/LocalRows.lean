import LinearMatroid.ChainLosers

/-! Independent prefix maxima give injective charges on each sorted row. -/
namespace LinearMatroid.LocalRows
open InversionMatch ExchangeCover SwapComponents ChainLosers
variable {α : Type} {M : Rank α} {R : α → α → Prop} {L W : Mask α}
  {q p t : Order α} {x y z : α}

/-- Each target can use its own two orders. The dot witnesses both
the exchange and the reversal between two probe-consistent orders. -/
theorem witness (ht : respects R t) (hp : respects R p) (hq : legal M R L q)
    (cover : ∀ x, edge M R y x → W x)
    (bits : ∀ x, W x → ¬ win M t x → L x)
    (earliest : ∀ x, t.pos x < t.pos y → q.pos x < q.pos y)
    (yes : win M t y) (no : ¬win M p y) :
    ∃ x, dot M q p y x ∧ edge M R y x ∧
      q.pos y < q.pos x ∧ t.pos y < t.pos x ∧ p.pos x < p.pos y := by
  have a : win M q y := by
    apply Classical.byContradiction
    intro lost
    obtain ⟨x,w,l,e,_⟩ := DirectExchange.opposite ht hq.1 yes lost
    exact hq.2 x (bits x (cover x e) l) w
  obtain ⟨x,d⟩ := existsDot a p
  have ne : y ≠ x := fun h => no (h.symm ▸ source (transpose d))
  obtain ⟨e,u,v⟩ := square hq.1 hp d ne
  have b : t.pos y ≠ t.pos x := fun h => ne (t.inj h)
  have g := earliest x
  exact ⟨x,d,e,u,by omega,v⟩

/-- Maximal prefixes of comparable targets are nested even if the
other targets are incomparable. -/
theorem nest {s : Order α} (hq : legal M R L q) (yz : R y z)
    (maximal : ∀ r, legal M R L r → ∀ a, r.pos a < r.pos z → s.pos a < s.pos z)
    (a : α) (h : q.pos a < q.pos y) : s.pos a < s.pos z :=
  maximal q hq a (Nat.lt_trans h (hq.1 _ _ yz))

/-- Two targets cannot use the same trigger when the upper left
rectangles nest and the second already contains the first target. -/
theorem separate {s r : Order α} (a : dot M q p y x) (b : dot M s r z x)
    (yz : s.pos y < s.pos z)
    (left : ∀ u, q.pos u < q.pos y → s.pos u < s.pos z)
    (right : ∀ u, p.pos u < p.pos x → r.pos u < r.pos x) : False := by
  have dead := (transpose a).2
  unfold live at dead
  rw [nextRect] at dead
  apply dead
  apply Rank.smaller _ (transpose b).1
  intro u h
  rcases h with h | h | h
  · subst u; exact Or.inr yz
  · exact Or.inl (right u h)
  · exact Or.inr (left u h)

/-- Use the same public tie order i for every maximal prefix in
the final transcript. Only the part before the trigger matters. -/
theorem tieNest {r i : Order α}
    (sub : ∀ u, p.pos u < p.pos y → r.pos u < r.pos z)
    (a : ∀ u v, p.pos u < p.pos v → p.pos v < p.pos y → i.pos u < i.pos v)
    (b : ∀ u v, r.pos u < r.pos z → r.pos v < r.pos z → i.pos u < i.pos v →
      r.pos u < r.pos v)
    (xy : p.pos x < p.pos y) (u : α) (ux : p.pos u < p.pos x) :
    r.pos u < r.pos x :=
  b u x (sub u (Nat.lt_trans ux xy)) (sub x xy) (a u x ux xy)

/-- Repeating with at most k rows per active centre, using both
directions and b = 8k, leaves at most half the active labels. -/
theorem halve {k m rows winners losers : Nat} (pos : 0 < k) (cap : rows ≤ k*m)
    (a : 8*k*winners ≤ 2*rows) (b : 8*k*losers ≤ 2*rows) :
    2*(winners+losers) ≤ m := by
  rw [Nat.mul_assoc] at a b
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm, Nat.mul_add]
  omega

end LinearMatroid.LocalRows
