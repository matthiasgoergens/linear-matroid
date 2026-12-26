import LinearMatroid.WireGap

/-! A budget for false span implications, shared across all nominations. -/
namespace LinearMatroid.SpanGap
open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- R x A means some antecedent for x has already been seen in A. -/
structure Budget (M : Rank α) (R : α → Mask α → Prop) (p : Mask α → Nat) : Prop where
  mono (x : α) (A : Mask α) : p A ≤ p (add x A)
  pay (x : α) (A : Mask α) : R x A → M.r A < M.r (add x A) → p A < p (add x A)

/-- A quotient supplies one possible budget. -/
theorem quotient (M Q : Rank α) (R : α → Mask α → Prop)
    (le : ∀ A, Q.r A ≤ M.r A)
    (lift : ∀ x A, Q.r A < Q.r (add x A) → M.r A < M.r (add x A))
    (span : ∀ x A, R x A → Q.r (add x A) ≤ Q.r A) :
    Budget M R (fun A => M.r A - Q.r A) := by
  constructor
  · intro x A
    have := lift x A
    have := M.step x A
    have := Q.step x A
    omega
  · intro x A e h
    have := span x A e
    have := le A
    omega

/-- Count wrong nominations in the original greedy scan, even though
the nomination rules may use suspended labels as free antecedents. -/
theorem wrong (M : Rank α) (R : α → Mask α → Prop) (p : Mask α → Nat)
    (b : Budget M R p) (H W : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (fire : ∀ x t, (∃ a, xs = a ++ x::t) → W x → R x (pool H allItems t)) :
    tally (fun x t => W x ∧ takeItem M allItems x t) xs + p H ≤
      M.r H + p allItems := by
  have bound (l : List α) (suf : ∃ a, xs = a ++ l) :
      tally (fun x t => W x ∧ takeItem M allItems x t) l +
      tally (pick M H allItems) l + p H ≤
      tally (takeItem M allItems) l + p (pool H allItems l) := by
    induction l with
    | nil => simp [tally,show pool H allItems [] = H by funext y; simp [pool,seen]]
    | cons x t ih =>
      obtain ⟨a,eq⟩ := suf
      specialize ih ⟨a ++ [x], by simp [eq]⟩
      have lift (u : pick M H allItems x t) : takeItem M allItems x t :=
        ⟨trivial, Rank.smaller (fun _ e => Or.inr e) u.2⟩
      have inc (w : W x) (u : pick M H allItems x t) :
          p (pool H allItems t) < p (add x (pool H allItems t)) :=
        b.pay _ _ (fire x t ⟨a,eq⟩ w) u.2
      have m := b.mono x (pool H allItems t)
      rw [show pool H allItems (x::t) = add x (pool H allItems t) by
        funext y; simp [pool,seen,allItems,add]; grind]
      simp only [tally]
      grind
  have u := bound xs ⟨[],rfl⟩
  have v := total M H allItems xs
  rw [show pool H allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at u v
  rw [greedy_rank, show seen allItems xs = allItems by funext x; simp [seen,full]] at u
  omega

/-- Each witness fits below the next firing set. The pivot must
increase rank there. Extra elements between firings are free. -/
inductive Pack (M : Rank α) (R : α → Mask α → Prop) : Mask α → Nat → Prop
  | empty (A) : Pack M R A 0
  | more {A B k x} : Pack M R B k → R x B → M.r B < M.r (add x B) →
      Sub (add x B) A → Pack M R A (k+1)

variable {M : Rank α} {R : α → Mask α → Prop}

theorem widen {A B : Mask α} {k} (s : Sub A B) (u : Pack M R A k) :
    Pack M R B k := by
  cases u with
  | empty => exact .empty _
  | more a b c d => exact .more a b c (fun y e => s y (d y e))

private theorem largest (P : Nat → Prop) (z : P 0) (n : Nat) :
    ∃ j, P j ∧ ∀ i, P i → i ≤ n → i ≤ j := by
  induction n with
  | zero => exact ⟨0,z,fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,fun _ _ e => e⟩
    obtain ⟨j,a,b⟩ := ih
    refine ⟨_,a,fun i e f => b i e ?_⟩
    have : i ≠ n+1 := fun eq => h (eq ▸ e)
    omega

/-- No loss in using potentials. The longest packing works. -/
theorem ofPack {d : Nat} (cap : ∀ k, Pack M R allItems k → k ≤ d) :
    ∃ p, Budget M R p ∧ p allItems ≤ d := by
  have ex (A : Mask α) : ∃ j, Pack M R A j ∧ ∀ k, Pack M R A k → k ≤ j := by
    obtain ⟨j,u,v⟩ := largest (Pack M R A) (.empty _) d
    exact ⟨_,u,fun k h => v k h (cap k (widen (fun _ _ => trivial) h))⟩
  let p := fun A => Classical.choose (ex A)
  have spec (A) : Pack M R A (p A) ∧ ∀ k, Pack M R A k → k ≤ p A :=
    Classical.choose_spec (ex A)
  refine ⟨p,⟨?_,?_⟩,cap _ (spec _).1⟩
  · intro x A
    exact (spec _).2 _ (widen (fun _ e => Or.inr e) (spec A).1)
  · intro x A r h
    exact (spec _).2 _ (.more (spec A).1 r h (fun _ e => e))

theorem packBound {p} (b : Budget M R p)
    (mono : ∀ A B, Sub A B → p A ≤ p B) {A k} (u : Pack M R A k) :
    k + p (fun _ => False) ≤ p A := by
  induction u with
  | empty A => simpa using mono (fun _ => False) A (fun _ e => False.elim e)
  | @more A B k x _ r h s ih =>
    have := b.pay x B r h
    have := mono _ _ s
    omega

/-- Each target has a short list of heads and free known predecessors. -/
def rules (targets : Mask α) (heads context : α → Mask α) (x : α) (A : Mask α) :=
  ∃ i, targets i ∧ heads i x ∧ Sub (context i) A ∧
    ∀ y, heads i y → y ≠ x → A y

theorem nominations (M : Rank α) (targets H W : Mask α) (heads context : α → Mask α)
    (xs : List α) (full : ∀ x, x ∈ xs) (d : Nat)
    (cap : ∀ k, Pack M (rules targets heads context) allItems k → k ≤ d)
    (nom : ∀ x t, (∃ a, xs = a ++ x::t) → W x →
      ∃ i, targets i ∧ heads i x ∧ (∀ y, context i y → y ∈ t) ∧
        ∀ y, heads i y → y ≠ x → ¬ H y → y ∈ t) :
    tally (fun x t => W x ∧ takeItem M allItems x t) xs ≤ M.r H + d := by
  obtain ⟨p,b,hp⟩ := ofPack cap
  have fire : ∀ x t, (∃ a, xs = a ++ x::t) → W x →
      rules targets heads context x (pool H allItems t) := by
    intro x t s w
    obtain ⟨i,a,c,f,g⟩ := nom x t s w
    refine ⟨i,a,c,fun y e => .inr ⟨f y e,trivial⟩,?_⟩
    intro y e ne
    by_cases h : H y
    · exact Or.inl h
    · exact Or.inr ⟨g y e ne h,trivial⟩
  have := wrong M _ p b H W xs full fire
  omega

end
end LinearMatroid.SpanGap
