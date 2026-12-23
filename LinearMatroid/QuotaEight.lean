import Std

/-! An eight-element interval hierarchy. The four pairs in order are
A = {0,1}, B = {2,3}, C = {4,5}, D = {6,7}. We use Boolean masks so
that permutations of one basis are literally the same input. -/
namespace LinearMatroid.QuotaEight

abbrev E := Fin 8
abbrev Mask := E → Bool
def card (s : Mask) : Nat := ((List.finRange 8).filter s).length

def feasible (s : Mask) : Bool :=
  decide (card s = 4) && (s 0 || s 1) && (s 2 || s 3) &&
    !(s 4 && s 5) && !(s 6 && s 7)

/-- The distinguished basis takes the first item of each pair. -/
def base (x : E) : Bool := decide (x.val % 2 = 0)

def swap (s : Mask) (x y : E) : Mask := fun z =>
  if z = x then false else if z = y then true else s z

theorem base_feasible : feasible base = true := by decide

/-- Edges in the fundamental graph at the distinguished basis. -/
def arc (x y : E) : Bool := base x && !base y && feasible (swap base x y)
def edge (x y : E) : Bool := arc x y || arc y x

/-- The edge 4--1 and its branches span all eight elements. -/
theorem spanning : edge 4 1 = true ∧
    ∀ x : E, x = 4 ∨ x = 1 ∨ edge x 4 = true ∨ edge x 1 = true ∨
      (edge x 3 = true ∧ edge 3 4 = true) ∨
      (edge x 6 = true ∧ edge 6 1 = true) := by decide

inductive Reach : E → E → Prop
  | refl (x) : Reach x x
  | link {x y} : edge x y = true → Reach x y
  | symm {x y} : Reach x y → Reach y x
  | trans {x y z} : Reach x y → Reach y z → Reach x z

theorem connected (x y : E) : Reach x y := by
  have hub (v : E) : Reach v 4 := by
    have h := (Reach.link spanning.1).symm
    rcases spanning.2 v with rfl|rfl|a|a|⟨a,b⟩|⟨a,b⟩
    · exact .refl _
    · exact h
    · exact .link a
    · exact .trans (.link a) h
    · exact .trans (.link a) (.link b)
    · exact .trans (.link a) (.trans (.link b) h)
  exact .trans (hub x) (hub y).symm

theorem no_universal_outsider :
    ∀ y : E, base y = false → ∃ x : E, base x = true ∧ feasible (swap base x y) = false := by
  decide

theorem no_universal_insider :
    ∀ x : E, base x = true → ∃ y : E, base y = false ∧ feasible (swap base x y) = false := by
  decide

def complement (s : Mask) : Mask := fun x => !(s x)
def dual (s : Mask) := feasible (complement s)

theorem dual_no_universal_outsider :
    ∀ y : E, complement base y = false →
      ∃ x : E, complement base x = true ∧ dual (swap (complement base) x y) = false := by
  decide

/-- A rank-four truncation of any higher-rank matroid has such a
presentation. Take F to be its family of bases. Every selected
four-set must be contained in a member of F, and every four-subset
of such a member must be selected. No matroid axioms are needed. -/
def Truncation (p : Mask → Bool) : Prop :=
  ∃ F : Mask → Prop, (∀ t, F t → 4 < card t) ∧
    ∀ s, p s = true ↔ card s = 4 ∧ ∃ t, F t ∧ ∀ i, s i = true → t i = true

private theorem obstruction {p : Mask → Bool} {s : Mask} (hs : p s = true)
    (size : ∀ x y, s x = true → s y = false → card (swap s x y) = 4)
    (h : ∀ y, s y = false → ∃ x, s x = true ∧ p (swap s x y) = false) :
    ¬ Truncation p := by
  rintro ⟨F,big,iffF⟩
  obtain ⟨c,t,ft,sub⟩ := (iffF s).mp hs
  have extra : ∃ y, s y = false ∧ t y = true := by
    apply Classical.byContradiction
    intro miss
    have eq : s = t := by
      funext i
      cases e : s i with
      | true => exact (sub i e).symm
      | false =>
        cases f : t i with
        | false => rfl
        | true => exact (miss ⟨i,e,f⟩).elim
    have := big t ft
    rw [eq] at c
    omega
  obtain ⟨y,sy,ty⟩ := extra
  obtain ⟨x,sx,bad⟩ := h y sy
  have ok : p (swap s x y) = true := by
    refine (iffF _).mpr ⟨size x y sx sy,t,ft,?_⟩
    intro i hi
    unfold swap at hi
    split at hi
    · contradiction
    split at hi
    · subst i; exact ty
    · exact sub i hi
  rw [bad] at ok
  contradiction

theorem no_truncation : ¬ Truncation feasible :=
  obstruction base_feasible (by decide) no_universal_outsider

theorem no_dual_truncation : ¬ Truncation dual :=
  obstruction (s:=complement base) (by decide) (by decide) dual_no_universal_outsider

end LinearMatroid.QuotaEight
