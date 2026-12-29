import Std

/-! An exchange walk through a marked eligibility edge is a relational
product. Its induced matching number is at most that of the marked graph. -/
namespace LinearMatroid.DenseAssignment

variable {X Y A B : Type}

def width (E : A → B → Prop) (t : Nat) :=
  ∀ n (a : Fin n → A) (b : Fin n → B),
    (∀ i j, E (a i) (b j) ↔ i = j) → n ≤ t

def via (L : X → A → Prop) (E : A → B → Prop) (R : B → Y → Prop) (x : X) (y : Y) :=
  ∃ a b, L x a ∧ E a b ∧ R b y

theorem product (L : X → A → Prop) (E : A → B → Prop) (R : B → Y → Prop)
    {t : Nat} (small : width E t) : width (via L E R) t := by
  intro n x y diag
  have ex (i : Fin n) := (diag i i).mpr rfl
  unfold via at ex
  let a i := Classical.choose (ex i)
  have hv (i) := Classical.choose_spec (ex i)
  let b i := Classical.choose (hv i)
  have spec (i) : L (x i) (a i) ∧ E (a i) (b i) ∧ R (b i) (y i) :=
    Classical.choose_spec (hv i)
  apply small n a b
  intro i j
  exact ⟨fun e => (diag i j).mp ⟨_,_,(spec i).1,e,(spec j).2.2⟩,
    by rintro rfl; exact (spec i).2.1⟩

-- Slots A, jobs B, the assigned slot of a job f.
variable (G H : A → B → Prop) (f : B → A)

inductive Walk : A → A → Prop
  | stay (x) : Walk x x
  | move {x y} (j : B) (ok : G x j) (tail : Walk (f j) y) : Walk x y

theorem append {x y z} (p : Walk G f x y) (q : Walk G f y z) :
    Walk G f x z := by
  induction p with
  | stay => exact q
  | move j ok _ ih => exact .move j ok (ih q)

def marked := via (Walk G f) H (fun j => Walk G f (f j))

theorem narrow {t : Nat} (h : width H t) : width (marked G H f) t :=
  product _ _ _ h

theorem sound (sub : ∀ x j, H x j → G x j) {x y} (p : marked G H f x y) :
    Walk G f x y := by
  obtain ⟨u,j,left,hit,right⟩ := p
  exact append G f left (.move j (sub _ _ hit) right)

/-- The residual path must avoid marked edges of both assignments. -/
inductive Clean : A → A → Prop
  | stay (x) : Clean x x
  | move {x y} (j : B) (ok : G x j) (new : ¬ H x j) (old : ¬ H (f j) j)
      (tail : Clean (f j) y) : Clean x y

theorem split {x y} (p : Walk G f x y) :
    marked G H f x y ∨ Clean G H f x y := by
  induction p with
  | stay x => exact .inr (.stay x)
  | @move x y j ok tail ih =>
    by_cases h : H x j
    · exact .inl ⟨x,j,.stay x,h,tail⟩
    by_cases h' : H (f j) j
    · exact .inl ⟨f j,j,.move j ok (.stay _),h',tail⟩
    rcases ih with ⟨u,k,left,hit,right⟩ | clean
    · exact .inl ⟨u,k,.move j ok left,hit,right⟩
    · exact .inr (.move j ok h h' clean)

end LinearMatroid.DenseAssignment
