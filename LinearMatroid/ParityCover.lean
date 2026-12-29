import Std

/-! Binary equations for covering hidden triples, evaluated as failure bits. -/
namespace LinearMatroid.ParityCover
open Classical
variable {ι : Type}

abbrev Bits (ι : Type) := ι → Bool
abbrev Row (ι : Type) := Bits ι → Bool

def triple (x y z : ι) : Row ι := fun b => !(b x ^^ b y ^^ b z)

theorem hit (x y z : ι) (b : Bits ι) (ok : triple x y z b = false) :
    b x = true ∨ b y = true ∨ b z = true := by
  unfold triple at ok
  cases h : b x <;> cases i : b y <;> cases j : b z <;> simp_all

inductive Span (E : Row ι → Prop) : Row ι → Prop
  | zero : Span E (fun _ => false)
  | gen {f} : E f → Span E f
  | plus {f g} : Span E f → Span E g → Span E (fun b => f b ^^ g b)

variable {E F : Row ι → Prop}

def solves (E : Row ι → Prop) (b : Bits ι) := ∀ f, E f → f b = false

theorem preserve (b : Bits ι) (ok : solves E b) : solves (Span E) b := by
  intro f h
  induction h with
  | zero => rfl
  | gen h => exact ok _ h
  | plus _ _ ih jh => simp [ih,jh]

theorem compress (sub : ∀ f, F f → E f) (full : ∀ f, E f → Span F f)
    (b : Bits ι) : solves E b ↔ solves F b :=
  ⟨fun h f e => h f (sub f e), fun h f e => preserve b h f (full f e)⟩

noncomputable def put (b : Bits ι) (i : ι) (v : Bool) : Bits ι :=
  fun j => if j = i then v else b j

def affine (f : Row ι) :=
  ∀ i, ∃ d : Bool, ∀ b, f (put b i true) = (f (put b i false) ^^ d)

theorem tripleAffine (x y z : ι) : affine (triple x y z) := by
  intro i
  refine ⟨decide (x = i) ^^ decide (y = i) ^^ decide (z = i), ?_⟩
  intro b
  by_cases X : x = i <;> by_cases Y : y = i <;> by_cases Z : z = i <;>
    simp [triple,put,X,Y,Z] <;> grind

theorem spanAffine (lin : ∀ f, E f → affine f) {f} (h : Span E f) : affine f := by
  induction h with
  | zero => exact fun _ => ⟨false,fun _ => rfl⟩
  | gen h => exact lin _ h
  | plus _ _ ih jh =>
    intro i
    obtain ⟨a,ha⟩ := ih i
    obtain ⟨b,hb⟩ := jh i
    refine ⟨a ^^ b, fun v => ?_⟩
    simp only [ha,hb]
    exact (by decide : ∀ p q c d : Bool,
      ((p ^^ c) ^^ (q ^^ d)) = ((p ^^ q) ^^ (c ^^ d))) _ _ _ _

def freeOn (s : List ι) (base b : Bits ι) := ∀ j, j ∉ s → b j = base j

theorem alternative (lin : ∀ f, E f → affine f) (s : List ι) (base : Bits ι) :
    (∃ b, freeOn s base b ∧ solves E b) ∨
    (∃ f, Span E f ∧ ∀ b, freeOn s base b → f b = true) := by
  induction s generalizing base with
  | nil =>
    by_cases h : solves E base
    · exact .inl ⟨base,fun _ _ => rfl,h⟩
    unfold solves at h
    simp only [not_forall] at h
    obtain ⟨f,e,t⟩ := h
    refine .inr ⟨f,.gen e,fun b hb => ?_⟩
    rw [show b = base by funext j; exact hb j (by simp)]
    grind
  | cons i s ih =>
    have lift (v b) (h : freeOn s (put base i v) b) : freeOn (i::s) base b := by
      intro j m
      simp at m
      simpa [put,m.1] using h j m.2
    rcases ih (put base i false) with ⟨b,h,e⟩|⟨f,hf,F⟩
    · exact .inl ⟨b,lift _ b h,e⟩
    rcases ih (put base i true) with ⟨b,h,e⟩|⟨g,hg,G⟩
    · exact .inl ⟨b,lift _ b h,e⟩
    have fix (v b) (h : freeOn (i::s) base b) :
        freeOn s (put base i v) (put b i v) := by
      intro j m
      by_cases u : j = i
      · simp [put,u]
      simp [put,u,h j (by simp [u,m])]
    obtain ⟨d,D⟩ := spanAffine lin hf i
    obtain ⟨e,L⟩ := spanAffine lin hg i
    have self (b : Bits ι) : put b i (b i) = b := by
      funext j; by_cases h : j = i <;> simp [put,h]
    right
    cases d with
    | false =>
      refine ⟨f,hf,fun b h => ?_⟩
      have p := F _ (fix false b h)
      have q := D b
      have r := self b
      cases t : b i <;> rw [t] at r <;> grind
    | true =>
      cases e with
      | false =>
        refine ⟨g,hg,fun b h => ?_⟩
        have p := G _ (fix true b h)
        have q := L b
        have r := self b
        cases t : b i <;> rw [t] at r <;> grind
      | true =>
        refine ⟨_,.plus hf hg,fun b h => ?_⟩
        have p := F _ (fix false b h)
        have q := G _ (fix true b h)
        have r := self b
        have d1 := D b
        have d2 := L b
        cases t : b i <;> rw [t] at r <;> grind

end LinearMatroid.ParityCover
