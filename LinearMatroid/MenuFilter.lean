import Std

/-! Filtering first differences in a family of predictions. -/
namespace LinearMatroid.MenuFilter
variable {α β : Type}

def First (w : α → Nat) (S : α → Prop) (a b : α → β) (x : α) :=
  S x ∧ a x ≠ b x ∧ ∀ y, S y → w y < w x → a y = b y

def Keep (w : α → Nat) (S : α → Prop) (A : (α → β) → Prop) (x : α) :=
  ∃ a, A a ∧ ∃ b, A b ∧ a x ≠ b x ∧ ∀ y, S y → w y < w x → a y = b y

variable {w : α → Nat} {S T : α → Prop} {A : (α → β) → Prop}
  {x : α} {a b : α → β}

theorem ownCoin (h : ∀ y, y ≠ x → (S y ↔ T y)) :
    Keep w S A x ↔ Keep w T A x := by
  have eq : ∀ y, w y < w x → (S y ↔ T y) :=
    fun y lt => h y (by intro e; subst y; omega)
  unfold Keep
  grind

theorem sampled : S x ∧ Keep w S A x ↔ ∃ a, A a ∧ ∃ b, A b ∧ First w S a b x := by
  unfold Keep First
  grind

/-- A prefix of the sorted sample suffices to test agreement at x.
Use the last member of that prefix as the comparison threshold. -/
theorem threshold (z : α)
    (early : ∃ c, A c ∧ ∃ d, A d ∧ c x ≠ d x ∧
      ∀ y, S y → w y < w z → c y = d y)
    (late : ∀ c, A c → ∀ d, A d → c x ≠ d x →
      ∃ y, S y ∧ w y ≤ w z ∧ c y ≠ d y) :
    Keep w S A x ↔ w x ≤ w z := by
  constructor
  · rintro ⟨c,hc,d,hd,ne,prev⟩
    obtain ⟨y,hy,le,ny⟩ := late c hc d hd ne
    exact Nat.le_of_not_gt (fun lt => ny (prev y hy (by omega)))
  · intro le
    obtain ⟨c,hc,d,hd,ne,prev⟩ := early
    exact ⟨c,hc,d,hd,ne,fun y hy lt => prev y hy (by omega)⟩

theorem preserve (sub : ∀ y, S y → T y) (ha : A a) (hb : A b)
    (f : First w T a b x) :
    First w (fun y => T y ∧ Keep w S A y) a b x := by
  exact ⟨⟨f.1,a,ha,b,hb,f.2.1,fun y h => f.2.2 y (sub y h)⟩,
    f.2.1,fun y h => f.2.2 y h.1⟩

/-- An affine dependence on earlier coordinates rules out a split.
Only the functional dependence is used. -/
theorem determined (D : α → Prop)
    (prior : ∀ z, D z → S z ∧ w z < w x)
    (dep : ∀ c, A c → ∀ d, A d → (∀ z, D z → c z = d z) → c x = d x) :
    ¬ Keep w S A x := by
  rintro ⟨c,hc,d,hd,ne,prev⟩
  exact ne (dep c hc d hd (fun z hz => prev z (prior z hz).1 (prior z hz).2))

end LinearMatroid.MenuFilter
