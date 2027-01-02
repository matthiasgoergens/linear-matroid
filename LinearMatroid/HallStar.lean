import LinearMatroid.HallTwo

/-! A scan with many redundant insertions and multiple protected insertions. -/
namespace LinearMatroid.HallStar
open InversionMatch DirectExchange ExchangeCover SwapComponents HallDelay HallSwitch HallTiming
variable {α : Type} {M : Rank α} {p q : Order α} {b c u : α} {E : Mask α}
    {R A : α → α → Prop} {S : Mask α}

/-- Every non-target step is either redundant or protected by a dot
later than c and every seed element. -/
theorem many (hq : respects R q) (j : Nat)
    (anc : ∀ i, q.pos i < j → A i c ∧ q.pos i < q.pos c)
    (before : ∀ i, q.pos i < j → p.pos i < p.pos c → E i)
    (wc : win M p c) (legal : ideal R E) (free : avail R E c)
    (start : raises M c E) (dead : ¬ raises M c (scan E q j))
    (safe : ∀ i, win M q i → q.pos i < j → ¬ S i →
      raises M i (scan E q (q.pos i)) →
      ∃ x, p.pos c < p.pos x ∧ (∀ v, E v → p.pos v < p.pos x) ∧
        flipAt M p x (fun v => q.pos v < q.pos i) i) :
    partner M R A S p c := by
  apply activeTrigger hq j anc _ before wc legal free start dead
  intro i w h l blocked
  apply Classical.byContradiction
  intro n
  obtain ⟨x,cx,prior,d⟩ := safe i w h n l
  apply blocked
  refine Rank.smaller ?_ (rev d).2.1
  rintro v (rfl|e|e)
  · exact Or.inl cx
  · exact Or.inl (prior v e)
  · exact Or.inr e

/-- A later dot permits one additional nonredundant insertion.
The prefix before that step can also contain redundant winners. -/
theorem protect (hq : respects R q) (j : Nat)
    (anc : ∀ i, q.pos i < j → A i c ∧ q.pos i < q.pos c)
    (before : ∀ i, q.pos i < j → p.pos i < p.pos c → E i)
    (wc : win M p c) (legal : ideal R E) (free : avail R E c)
    (start : raises M c E) (dead : ¬ raises M c (scan E q j))
    (skip : ∀ i, win M q i → q.pos i < j → ¬ S i → i ≠ u →
      ¬ raises M i (scan E q (q.pos i)))
    (prior : ∀ i, E i → p.pos i < p.pos b) (cb : p.pos c < p.pos b)
    (dotB : flipAt M p b (fun i => q.pos i < q.pos u) u) :
    partner M R A S p c := by
  apply many hq j anc before wc legal free start dead
  intro i w h n l
  by_cases eq : i = u
  · subst i
    exact ⟨b,cb,prior,dotB⟩
  · exact False.elim (skip i w h n eq l)

end LinearMatroid.HallStar
