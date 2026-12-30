import LinearMatroid.PrefixRebuild

/-! Charge a whole batch, including nonwinners. The number of true
winners in it pays for progress in an independent retry. -/
namespace LinearMatroid.BatchRebuild
open Classical LocalTimes PairCert PrefixRebuild
variable {α : Type} {M : Rank α} {lt : α → α → Prop}
variable {C T V H L : Mask α}

/-- Even when losing elements are forced, none of the remaining
losers can become a winner. -/
theorem remain : Sub (winners M lt (fun z => C z ∨ L z) T (fun z => V z ∧ ¬ L z))
    (fun z => winners M lt C T V z ∧ ¬ L z) := by
  intro x h
  refine ⟨⟨h.1.1, fun bad => h.2 ?_⟩, h.1.2⟩
  intro inc
  apply bad
  apply Rank.smaller _ inc
  simp only [Sub, floorSet]
  grind

theorem partition (A B : Mask α) (xs : List α) :
    sizeOfMask (fun x => A x ∧ B x) xs +
    sizeOfMask (fun x => A x ∧ ¬ B x) xs = sizeOfMask A xs := by
  unfold sizeOfMask
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tally] at *
    by_cases a : A x <;> by_cases b : B x <;> simp [a,b] <;> omega

theorem descent (E : Ground α) :
    card E (fun z => winners M lt C T V z ∧ L z) +
    card E (winners M lt (fun z => C z ∨ L z) T (fun z => V z ∧ ¬ L z))
    ≤ card E (winners M lt C T V) := by
  unfold card
  exact Nat.le_trans (Nat.add_le_add_left (CircuitQuota.mono remain E.xs) _)
    (Nat.le_of_eq (partition _ _ E.xs))

/-- For the analysis we can insert every covered winner into the
sample. Each uncovered label still wins on individual insertion. -/
theorem expose (E : Ground α) {y : α}
    (trans : ∀ a b c, lt a b → lt b c → lt a c) (irr : ¬ lt y y)
    (old : covers M lt C T H V)
    (miss : ¬ spans M (floorSet lt C T H y) y) :
    winners M lt C T (add y V) y :=
  hit E trans irr old miss

theorem restore (E : Ground α)
    (child : covers M lt (fun z => C z ∨ L z) T H (fun z => V z ∧ ¬ L z)) :
    covers M lt C T (fun z => L z ∨ H z) V := by
  intro x v
  by_cases h : L x
  · exact TreeSpans.flat E.xs E.full (fun _ a => a)
      (show floorSet lt C T (fun z => L z ∨ H z) x x from Or.inr (Or.inl (Or.inl h))) rfl
  intro inc
  apply child x ⟨v,h⟩
  apply Rank.smaller _ inc
  simp only [Sub,floorSet]
  grind

/-- Multiply by 1+p/2 for a tail, by 1/2 for a head. -/
theorem coin (p : Rat) : (1-p)*(1+p/2)+p/2 ≤ 1 := by
  have : 0 ≤ p*p := by
    by_cases h : 0 ≤ p
    · exact Rat.mul_nonneg h h
    have g : 0 ≤ -p := by grind
    have := Rat.mul_nonneg g g
    grind
  grind

/-- The two alternatives share the current violation list. All
quantities may be conditional expectations. u is the decaying
part of the retry's additive error per original winner. -/
theorem retry (cost list sample future d b a f delta u : Rat)
    (nb : 0 ≤ b) (pay : 2*a ≤ f)
    (bill : list ≤ a*b + delta*d)
    (first : sample ≤ f*d)
    (again : future ≤ f*(d-b) + (2*delta+u)*d)
    (stop : cost ≤ list+sample) (go : cost ≤ list+future) :
    cost ≤ f*d + (2*delta+u/2)*d := by
  have := Rat.mul_nonneg nb (show 0 ≤ f-2*a by grind)
  grind

/-- Stopping or continuing with equal probability. The next trial
may start with a smaller winner count than the upper bound d-b. -/
theorem geometric (cost list sample future d b a f delta : Rat)
    (nb : 0 ≤ b) (pay : 2*a ≤ f)
    (bill : list ≤ a*b + delta*d)
    (first : sample ≤ f*d)
    (again : future ≤ (f+2*delta)*(d-b))
    (nn : 0 ≤ delta)
    (coinFlip : 2*cost = 2*list+sample+future) :
    cost ≤ (f+2*delta)*d := by
  have := Rat.mul_nonneg nb (show 0 ≤ f-2*a by grind)
  have := Rat.mul_nonneg nb nn
  grind

end LinearMatroid.BatchRebuild
