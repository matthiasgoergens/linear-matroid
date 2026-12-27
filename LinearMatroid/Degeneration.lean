/-! The decision-tree core of the degeneration inequality and of the
easy half of the relaxation step (FOR_CODEX.md §156, items 1 and 2).

Nothing here mentions matroids. A comparison tree over a label type
queries pairs of labels and branches on a Boolean oracle; an oracle is
any function `α → α → Bool`, and a class of oracles is any predicate
(the intended instance is "`o a b` decides `w a < w b` for an
injective weight `w`").

Degeneration. Labels are split as `α ⊕ β`. For oracles `o₁` on `α` and
`o₂` on `β`, `join o₁ o₂` is the oracle that agrees with them inside
each side and puts every label of `α` before every label of `β`. If a
tree of depth `k` answers correctly on all joins of two non-empty
classes, in the sense that the answer to each of two subproblems can be
read off its output, then there are trees for the two subproblems whose
depths sum to at most `k`. Cross comparisons are pruned because their
answers are forced. This is the additive part
`D(M) ≥ D(M|X) + D(M/X)` of the inequality once one knows that the
optimum of `M` on such an order is the union of the two optima; that
matroid fact and the component terms `c` are not formalised.

Relaxation. If the wanted answer is a function of the answer a tree
gives and of one further comparison chosen by that answer, one more
level suffices. This is the shape of `D(M′) ≤ D(M) + 1`. -/
namespace LinearMatroid.Degeneration

universe u v w

/-- A comparison decision tree with labels in `α` and outputs in `γ`. -/
inductive Tree (α : Type u) (γ : Type v) where
  | leaf (g : γ)
  | node (a b : α) (yes no : Tree α γ)

variable {α : Type u} {β : Type u} {γ : Type v} {γ₁ : Type w} {γ₂ : Type w}

def depth : Tree α γ → Nat
  | .leaf _ => 0
  | .node _ _ y n => max (depth y) (depth n) + 1

/-- Run a tree against an oracle. -/
def eval (o : α → α → Bool) : Tree α γ → γ
  | .leaf g => g
  | .node a b y n => if o a b then eval o y else eval o n

/-- `T` computes `f` on every oracle of the class `S`. -/
def Solves (T : Tree α γ) (S : (α → α → Bool) → Prop) (f : (α → α → Bool) → γ) : Prop :=
  ∀ o, S o → eval o T = f o

/-- The separated oracle: `o₁` inside `α`, `o₂` inside `β`, and every
label of `α` before every label of `β`. -/
def join (o₁ : α → α → Bool) (o₂ : β → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl a, .inl a' => o₁ a a'
  | .inr b, .inr b' => o₂ b b'
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false

/-- The product adversary. A tree whose output determines, through `p₁`
and `p₂`, the answers `f₁ o₁` and `f₂ o₂` on every separated oracle
`join o₁ o₂` with `o₁` in `S₁` and `o₂` in `S₂` yields trees for the
two subproblems whose depths sum to at most its own. -/
theorem split (p₁ : γ → γ₁) (p₂ : γ → γ₂)
    (f₁ : (α → α → Bool) → γ₁) (f₂ : (β → β → Bool) → γ₂) (T : Tree (α ⊕ β) γ) :
    ∀ (S₁ : (α → α → Bool) → Prop) (S₂ : (β → β → Bool) → Prop),
      (∃ o, S₁ o) → (∃ o, S₂ o) →
      (∀ o₁ o₂, S₁ o₁ → S₂ o₂ →
        p₁ (eval (join o₁ o₂) T) = f₁ o₁ ∧ p₂ (eval (join o₁ o₂) T) = f₂ o₂) →
      ∃ (T₁ : Tree α γ₁) (T₂ : Tree β γ₂),
        depth T₁ + depth T₂ ≤ depth T ∧ Solves T₁ S₁ f₁ ∧ Solves T₂ S₂ f₂ := by
  induction T with
  | leaf g =>
    intro S₁ S₂ ⟨o₁,s₁⟩ ⟨o₂,s₂⟩ H
    refine ⟨.leaf (p₁ g), .leaf (p₂ g), Nat.le_refl _, ?_, ?_⟩
    · intro o so
      exact (H o o₂ so s₂).1
    · intro o so
      exact (H o₁ o s₁ so).2
  | node x y Ty Tn ihy ihn =>
    intro S₁ S₂ h₁ h₂ H
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        -- a comparison inside `α`: split the first class
        by_cases hp : ∃ o, S₁ o ∧ o a a' = true
        · by_cases hn : ∃ o, S₁ o ∧ o a a' = false
          · obtain ⟨A₁,A₂,hA,hA₁,hA₂⟩ := ihy (fun o => S₁ o ∧ o a a' = true) S₂ hp h₂
              (fun o₁ o₂ s₁ s₂ => by
                have := H o₁ o₂ s₁.1 s₂
                simpa only [eval,join,s₁.2,ite_true] using this)
            obtain ⟨B₁,B₂,hB,hB₁,hB₂⟩ := ihn (fun o => S₁ o ∧ o a a' = false) S₂ hn h₂
              (fun o₁ o₂ s₁ s₂ => by
                have := H o₁ o₂ s₁.1 s₂
                simpa only [eval,join,s₁.2,Bool.false_eq_true,ite_false] using this)
            have first : Solves (.node a a' A₁ B₁) S₁ f₁ := by
              intro o so
              cases e : o a a' with
              | true =>
                have := hA₁ o ⟨so,e⟩
                simpa only [eval,e,ite_true] using this
              | false =>
                have := hB₁ o ⟨so,e⟩
                simpa only [eval,e,Bool.false_eq_true,ite_false] using this
            by_cases hd : depth A₂ ≤ depth B₂
            · refine ⟨.node a a' A₁ B₁, A₂, ?_, first, hA₂⟩
              simp only [depth]
              omega
            · refine ⟨.node a a' A₁ B₁, B₂, ?_, first, hB₂⟩
              simp only [depth]
              omega
          · have all : ∀ o, S₁ o → o a a' = true := by
              intro o so
              cases e : o a a' with
              | true => rfl
              | false => exact absurd ⟨o,so,e⟩ hn
            obtain ⟨A₁,A₂,hA,hA₁,hA₂⟩ := ihy S₁ S₂ h₁ h₂
              (fun o₁ o₂ s₁ s₂ => by
                have := H o₁ o₂ s₁ s₂
                simpa only [eval,join,all o₁ s₁,ite_true] using this)
            refine ⟨A₁, A₂, ?_, hA₁, hA₂⟩
            simp only [depth]
            omega
        · have all : ∀ o, S₁ o → o a a' = false := by
            intro o so
            cases e : o a a' with
            | false => rfl
            | true => exact absurd ⟨o,so,e⟩ hp
          obtain ⟨B₁,B₂,hB,hB₁,hB₂⟩ := ihn S₁ S₂ h₁ h₂
            (fun o₁ o₂ s₁ s₂ => by
              have := H o₁ o₂ s₁ s₂
              simpa only [eval,join,all o₁ s₁,Bool.false_eq_true,ite_false] using this)
          refine ⟨B₁, B₂, ?_, hB₁, hB₂⟩
          simp only [depth]
          omega
      | inr b =>
        -- a cross comparison, answered "yes" for free
        obtain ⟨A₁,A₂,hA,hA₁,hA₂⟩ := ihy S₁ S₂ h₁ h₂
          (fun o₁ o₂ s₁ s₂ => by
            have := H o₁ o₂ s₁ s₂
            simpa only [eval,join,ite_true] using this)
        refine ⟨A₁, A₂, ?_, hA₁, hA₂⟩
        simp only [depth]
        omega
    | inr b =>
      cases y with
      | inl a =>
        -- a cross comparison, answered "no" for free
        obtain ⟨B₁,B₂,hB,hB₁,hB₂⟩ := ihn S₁ S₂ h₁ h₂
          (fun o₁ o₂ s₁ s₂ => by
            have := H o₁ o₂ s₁ s₂
            simpa only [eval,join,Bool.false_eq_true,ite_false] using this)
        refine ⟨B₁, B₂, ?_, hB₁, hB₂⟩
        simp only [depth]
        omega
      | inr b' =>
        -- a comparison inside `β`: split the second class
        by_cases hp : ∃ o, S₂ o ∧ o b b' = true
        · by_cases hn : ∃ o, S₂ o ∧ o b b' = false
          · obtain ⟨A₁,A₂,hA,hA₁,hA₂⟩ := ihy S₁ (fun o => S₂ o ∧ o b b' = true) h₁ hp
              (fun o₁ o₂ s₁ s₂ => by
                have := H o₁ o₂ s₁ s₂.1
                simpa only [eval,join,s₂.2,ite_true] using this)
            obtain ⟨B₁,B₂,hB,hB₁,hB₂⟩ := ihn S₁ (fun o => S₂ o ∧ o b b' = false) h₁ hn
              (fun o₁ o₂ s₁ s₂ => by
                have := H o₁ o₂ s₁ s₂.1
                simpa only [eval,join,s₂.2,Bool.false_eq_true,ite_false] using this)
            have second : Solves (.node b b' A₂ B₂) S₂ f₂ := by
              intro o so
              cases e : o b b' with
              | true =>
                have := hA₂ o ⟨so,e⟩
                simpa only [eval,e,ite_true] using this
              | false =>
                have := hB₂ o ⟨so,e⟩
                simpa only [eval,e,Bool.false_eq_true,ite_false] using this
            by_cases hd : depth A₁ ≤ depth B₁
            · refine ⟨A₁, .node b b' A₂ B₂, ?_, hA₁, second⟩
              simp only [depth]
              omega
            · refine ⟨B₁, .node b b' A₂ B₂, ?_, hB₁, second⟩
              simp only [depth]
              omega
          · have all : ∀ o, S₂ o → o b b' = true := by
              intro o so
              cases e : o b b' with
              | true => rfl
              | false => exact absurd ⟨o,so,e⟩ hn
            obtain ⟨A₁,A₂,hA,hA₁,hA₂⟩ := ihy S₁ S₂ h₁ h₂
              (fun o₁ o₂ s₁ s₂ => by
                have := H o₁ o₂ s₁ s₂
                simpa only [eval,join,all o₂ s₂,ite_true] using this)
            refine ⟨A₁, A₂, ?_, hA₁, hA₂⟩
            simp only [depth]
            omega
        · have all : ∀ o, S₂ o → o b b' = false := by
            intro o so
            cases e : o b b' with
            | false => rfl
            | true => exact absurd ⟨o,so,e⟩ hp
          obtain ⟨B₁,B₂,hB,hB₁,hB₂⟩ := ihn S₁ S₂ h₁ h₂
            (fun o₁ o₂ s₁ s₂ => by
              have := H o₁ o₂ s₁ s₂
              simpa only [eval,join,all o₂ s₂,Bool.false_eq_true,ite_false] using this)
          refine ⟨B₁, B₂, ?_, hB₁, hB₂⟩
          simp only [depth]
          omega

/-- The degeneration step for an answer function. `T` computes `F` on a
class `S` of oracles on `α ⊕ β`. The separated oracles built from `S₁`
and `S₂` lie in `S`, and on them `F` determines `f₁` and `f₂`. Then the
two subproblems have trees whose depths sum to at most `depth T`. -/
theorem degeneration (S : (α ⊕ β → α ⊕ β → Bool) → Prop) (F : (α ⊕ β → α ⊕ β → Bool) → γ)
    (S₁ : (α → α → Bool) → Prop) (S₂ : (β → β → Bool) → Prop)
    (f₁ : (α → α → Bool) → γ₁) (f₂ : (β → β → Bool) → γ₂)
    (p₁ : γ → γ₁) (p₂ : γ → γ₂) (T : Tree (α ⊕ β) γ)
    (solves : Solves T S F) (ne₁ : ∃ o, S₁ o) (ne₂ : ∃ o, S₂ o)
    (sub : ∀ o₁ o₂, S₁ o₁ → S₂ o₂ → S (join o₁ o₂))
    (fac₁ : ∀ o₁ o₂, S₁ o₁ → S₂ o₂ → p₁ (F (join o₁ o₂)) = f₁ o₁)
    (fac₂ : ∀ o₁ o₂, S₁ o₁ → S₂ o₂ → p₂ (F (join o₁ o₂)) = f₂ o₂) :
    ∃ (T₁ : Tree α γ₁) (T₂ : Tree β γ₂),
      depth T₁ + depth T₂ ≤ depth T ∧ Solves T₁ S₁ f₁ ∧ Solves T₂ S₂ f₂ := by
  refine split p₁ p₂ f₁ f₂ T S₁ S₂ ne₁ ne₂ ?_
  intro o₁ o₂ s₁ s₂
  rw [solves _ (sub o₁ o₂ s₁ s₂)]
  exact ⟨fac₁ o₁ o₂ s₁ s₂, fac₂ o₁ o₂ s₁ s₂⟩

/-- The same as a lower bound: if the first subproblem needs depth
`d₁` and the second depth `d₂`, the whole problem needs `d₁ + d₂`. -/
theorem lower_bound (S : (α ⊕ β → α ⊕ β → Bool) → Prop) (F : (α ⊕ β → α ⊕ β → Bool) → γ)
    (S₁ : (α → α → Bool) → Prop) (S₂ : (β → β → Bool) → Prop)
    (f₁ : (α → α → Bool) → γ₁) (f₂ : (β → β → Bool) → γ₂)
    (p₁ : γ → γ₁) (p₂ : γ → γ₂) (d₁ d₂ : Nat)
    (ne₁ : ∃ o, S₁ o) (ne₂ : ∃ o, S₂ o)
    (sub : ∀ o₁ o₂, S₁ o₁ → S₂ o₂ → S (join o₁ o₂))
    (fac₁ : ∀ o₁ o₂, S₁ o₁ → S₂ o₂ → p₁ (F (join o₁ o₂)) = f₁ o₁)
    (fac₂ : ∀ o₁ o₂, S₁ o₁ → S₂ o₂ → p₂ (F (join o₁ o₂)) = f₂ o₂)
    (low₁ : ∀ T₁ : Tree α γ₁, Solves T₁ S₁ f₁ → d₁ ≤ depth T₁)
    (low₂ : ∀ T₂ : Tree β γ₂, Solves T₂ S₂ f₂ → d₂ ≤ depth T₂)
    (T : Tree (α ⊕ β) γ) (solves : Solves T S F) : d₁ + d₂ ≤ depth T := by
  obtain ⟨T₁,T₂,h,h₁,h₂⟩ :=
    degeneration S F S₁ S₂ f₁ f₂ p₁ p₂ T solves ne₁ ne₂ sub fac₁ fac₂
  have := low₁ T₁ h₁
  have := low₂ T₂ h₂
  omega

/-- Replace every leaf `g` by one comparison `u g : v g` and outputs
`h g true`, `h g false`. -/
def extend (u v : γ → α) (h : γ → Bool → γ₁) : Tree α γ → Tree α γ₁
  | .leaf g => .node (u g) (v g) (.leaf (h g true)) (.leaf (h g false))
  | .node a b y n => .node a b (extend u v h y) (extend u v h n)

theorem depth_extend (u v : γ → α) (h : γ → Bool → γ₁) (T : Tree α γ) :
    depth (extend u v h T) = depth T + 1 := by
  induction T with
  | leaf g => simp only [extend,depth,Nat.max_self]
  | node a b y n hy hn => simp only [extend,depth,hy,hn]; omega

theorem eval_extend (u v : γ → α) (h : γ → Bool → γ₁) (o : α → α → Bool) (T : Tree α γ) :
    eval o (extend u v h T) = h (eval o T) (o (u (eval o T)) (v (eval o T))) := by
  induction T with
  | leaf g => cases e : o (u g) (v g) <;> simp [extend,eval,e]
  | node a b y n hy hn => cases e : o a b <;> simp [extend,eval,e,hy,hn]

/-- One more comparison. If `f'` is a function of the answer `f` and of
one comparison chosen by that answer, a tree for `f` gives a tree for
`f'` that is one level deeper. -/
theorem one_more (S : (α → α → Bool) → Prop) (f : (α → α → Bool) → γ)
    (f' : (α → α → Bool) → γ₁) (u v : γ → α) (h : γ → Bool → γ₁)
    (rel : ∀ o, S o → f' o = h (f o) (o (u (f o)) (v (f o))))
    (T : Tree α γ) (solves : Solves T S f) :
    ∃ T' : Tree α γ₁, depth T' = depth T + 1 ∧ Solves T' S f' := by
  refine ⟨extend u v h T, depth_extend u v h T, ?_⟩
  intro o so
  rw [eval_extend,solves o so,rel o so]

end LinearMatroid.Degeneration
