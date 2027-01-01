import LinearMatroid.DoubleSample

/-! Reusing one row filter under deletions selected after sampling. -/
namespace LinearMatroid.Revalidate

variable {α : Type}
abbrev Keys (α : Type) := α → Prop
def Sub (A B : Keys α) := ∀ x, A x → B x
def beforeKey (lt : α → α → Prop) (S : Keys α) (x : α) : Keys α :=
  fun y => S y ∧ lt y x
def win (lt : α → α → Prop) (span : Keys α → Keys α) (S : Keys α) : Keys α :=
  fun x => S x ∧ ¬ span (beforeKey lt S x) x

/-- 'generated' says that the greedy prefix spans the clean prefix.
'light' says that a rejected key is spanned by its cheaper assignees.
Only the clean greedy winners need survive in the full query. -/
theorem stable (lt : α → α → Prop) (span : Keys α → Keys α)
    (earlier : ∀ x y z, lt x y → lt y z → lt x z)
    (trans : ∀ {A B : Keys α}, Sub A (span B) → Sub (span A) (span B))
    (ext : ∀ A, Sub A (span A))
    (clean assigned keep live : Keys α)
    (generated : ∀ x, Sub (beforeKey lt clean x)
      (span (beforeKey lt (win lt span clean) x)))
    (light : ∀ x, ¬ keep x → span (beforeKey lt assigned x) x)
    (safe : Sub assigned clean)
    (intact : Sub (win lt span clean) live) :
    win lt span (fun y => live y ∧ keep y) = win lt span live := by
  have mono {A B : Keys α} (h : Sub A B) : Sub (span A) (span B) :=
    trans (fun y hy => ext B y (h y hy))
  have covered (x : α) (hx : ¬ keep x) :
      span (beforeKey lt (win lt span clean) x) x :=
    trans (fun y hy => generated x y ⟨safe y hy.1, hy.2⟩) x (light x hx)
  have kept : Sub (win lt span clean) keep := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact hx.2 (mono (fun y hy => ⟨hy.1.1, hy.2⟩) x (covered x hn))
  funext x
  apply propext
  constructor
  · intro h
    refine ⟨h.1.1, fun bad => h.2 (trans ?_ x bad)⟩
    intro y hy
    by_cases k : keep y
    · exact ext _ y ⟨⟨hy.1,k⟩,hy.2⟩
    · exact mono (fun z hz => ⟨⟨intact z hz.1,kept z hz.1⟩,
        earlier z y x hz.2 hy.2⟩) y (covered y k)
  · intro h
    refine ⟨⟨h.1, ?_⟩, fun bad => h.2 (mono (fun y hy => ⟨hy.1.1,hy.2⟩) x bad)⟩
    apply Classical.byContradiction
    intro hn
    exact h.2 (mono (fun y hy => ⟨intact y hy.1,hy.2⟩) x (covered x hn))

end LinearMatroid.Revalidate
