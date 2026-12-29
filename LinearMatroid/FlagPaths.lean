import LinearMatroid.InversionMatch

/-! Greedy disagreements along a flag. Only the observable properties
of the layer order and its greedy basis are needed. -/
namespace LinearMatroid.FlagPaths
open InversionMatch
variable {α : Type} {M : Rank α} {p q : Order α}

structure Flag (M : Rank α) (p q : Order α) where
  row : α → Nat
  sorted : ∀ {x y}, p.pos x < p.pos y → row x ≤ row y
  single : ∀ {x y}, win M p x → win M p y → row x = row y → x = y
  cheapest : ∀ {x y}, win M p x → row x = row y → q.pos x ≤ q.pos y

structure Edge (M : Rank α) (p q : Order α) where
  b : α
  x : α
  ok : paired M p q b x

variable (f : Flag M p q) (a d : Edge M p q)

def empty (i : Nat) := ∀ y, f.row y = i → ¬ win M q y

theorem forward : f.row a.b < f.row a.x := by
  obtain ⟨h,l⟩ := inversion a.ok
  exact Nat.lt_of_le_of_ne (f.sorted h) (fun e =>
    Nat.not_le_of_gt l (f.cheapest a.ok.1.1 e))

theorem same (h : f.row a.b = f.row d.b) : a = d := by
  have e := f.single a.ok.1.1 d.ok.1.1 h
  cases a with
  | mk b x u =>
    cases d with
    | mk c y v =>
      change b = c at e
      subst c
      cases endpoint u.2.2 v.2.2 u.2.1.2 v.2.1.2
      rfl

inductive From (i : Nat) : Edge M p q → Prop
  | start {a : Edge M p q} : f.row a.b = i → From i a
  | step {a d : Edge M p q} : From i a → f.row a.x = f.row d.b → From i d

theorem rooted (a : Edge M p q) : ∃ i, empty f i ∧ From f i a := by
  by_cases h : empty f (f.row a.b)
  · exact ⟨_, h, .start rfl⟩
  simp only [empty, Classical.not_forall, Classical.not_not] at h
  obtain ⟨y,e,w⟩ := h
  have no : ¬ win M p y := fun t => a.ok.1.2 (f.single t a.ok.1.1 e ▸ w)
  obtain ⟨b,v,_⟩ := matching w no
  let z : Edge M p q := ⟨b,y,reversePair v⟩
  have lt : f.row z.b < f.row a.b := Nat.lt_of_lt_of_eq (forward f z) e
  obtain ⟨i,u,t⟩ := rooted z
  exact ⟨i,u,.step t e⟩
termination_by f.row a.b

theorem ordered (a d : Edge M p q) {i : Nat} (u : From f i a) (v : From f i d)
    (lt : f.row a.b < f.row d.b) :
    f.row a.x ≤ f.row d.b ∧ q.pos d.b ≤ q.pos a.x := by
  have lower : ∀ {z}, From f i z → i ≤ f.row z.b := by
    intro z h
    induction h with
    | start e => omega
    | @step s t _ e ih => have := forward f s; omega
  cases v with
  | start e => have := lower u; omega
  | @step s t h e =>
    rcases Nat.lt_trichotomy (f.row a.b) (f.row s.b) with l|l|l
    · obtain ⟨r,w⟩ := ordered a s u h l
      have := (inversion s.ok).2
      have := f.cheapest d.ok.1.1 e.symm
      have := forward f s
      constructor <;> omega
    · cases same f a s l
      exact ⟨Nat.le_of_eq e, f.cheapest d.ok.1.1 e.symm⟩
    · obtain ⟨r,_⟩ := ordered s a h u l
      omega
termination_by f.row a.b + f.row d.b
decreasing_by all_goals have := forward f s; omega

/-- Each disagreement can be coloured by a vacant layer. In each
colour both projections occur in strictly decreasing weight order. -/
theorem colour : ∃ c : Edge M p q → Nat, (∀ z, empty f (c z)) ∧
    ∀ u v, c u = c v → f.row u.b < f.row v.b →
      f.row u.x < f.row v.x ∧ q.pos v.b < q.pos u.b ∧ q.pos v.x < q.pos u.x := by
  let c := fun z => Classical.choose (rooted f z)
  have hc : ∀ z, empty f (c z) ∧ From f (c z) z :=
    fun z => Classical.choose_spec (rooted f z)
  refine ⟨c, fun z => (hc z).1, ?_⟩
  intro u v eq lt
  have hv := (hc v).2
  rw [← eq] at hv
  obtain ⟨h,g⟩ := ordered f u v (hc u).2 hv lt
  have := forward f v
  have := (inversion u.ok).2
  have := (inversion v.ok).2
  exact ⟨by omega, by omega, by omega⟩

end LinearMatroid.FlagPaths
