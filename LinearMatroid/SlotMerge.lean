import Std

/-! Exact reduction for one compressed binary tree after fixing the two
row deletion sets. A leaf bit records demand. A fork bit records whether
every blocker has been paid for. The second fork premise checks every
descendant leaf, including leaves with no demand. -/
namespace LinearMatroid.SlotMerge

inductive Tree where
  | leaf (needed : Bool)
  | fork (allowed : Bool) (l r : Tree)

open Tree

def forks : Tree → Nat
  | leaf _ => 0
  | fork _ l r => forks l + forks r + 1

/-- Number of purchased slots. -/
inductive Plan : Tree → Nat → Prop where
  | skip : Plan (leaf false) 0
  | single (b) : Plan (leaf b) 1
  | merge (l r) : Plan (fork true l r) 1
  | split {a l r i j} : Plan l i → Plan r j → Plan (fork a l r) (i+j)

/-- Unit costs before scaling by k. The last index certifies that all
leaf vertices below this node are selected when true. -/
inductive Cover : Tree → Nat → Bool → Prop where
  | skip : Cover (leaf false) 0 false
  | single (b) : Cover (leaf b) 1 true
  | pay {a l r i j u v} : Cover l i u → Cover r j v →
      Cover (fork a l r) (i+j+1) (u && v)
  | save {l r i j} : Cover l i true → Cover r j true →
      Cover (fork true l r) (i+j) true

theorem fullCost {t c b} (h : Cover t c b) :
    b = true → forks t + 1 ≤ c := by
  induction h with
  | skip => simp
  | single => simp [forks]
  | pay _ _ l r =>
    simp only [Bool.and_eq_true, forks]
    intro e
    have := l e.1
    have := r e.2
    omega
  | save _ _ l r =>
    simp only [forks]
    have := l rfl
    have := r rfl
    omega

theorem decode {t c b} (h : Cover t c b) :
    ∃ p, Plan t p ∧ forks t + p ≤ c := by
  induction h with
  | skip => exact ⟨0,.skip,Nat.le_refl _⟩
  | single b => exact ⟨1,.single b,Nat.le_refl _⟩
  | pay _ _ l r =>
    obtain ⟨i,a,hi⟩ := l
    obtain ⟨j,b,hj⟩ := r
    exact ⟨i+j,.split a b,by simp only [forks]; omega⟩
  | save a b _ _ =>
    have := fullCost a rfl
    have := fullCost b rfl
    exact ⟨1,.merge _ _,by simp only [forks]; omega⟩

/-- Eligibility is inherited by descendants of an eligible node. -/
def Clear : Tree → Prop
  | leaf _ => True
  | fork a l r => a = true ∧ Clear l ∧ Clear r

def Valid : Tree → Prop
  | leaf _ => True
  | fork a l r => Valid l ∧ Valid r ∧ (a = true → Clear l ∧ Clear r)

theorem allPaid (t : Tree) (h : Clear t) : Cover t (forks t + 1) true := by
  induction t with
  | leaf b => exact .single b
  | fork a l r ih jh =>
    simp only [Clear] at h
    obtain ⟨rfl,u,v⟩ := h
    rw [show forks (fork true l r) + 1 = forks l + 1 + (forks r + 1) by
      simp only [forks]; omega]
    exact .save (ih u) (jh v)

theorem encode {t p} (h : Plan t p) (ok : Valid t) :
    ∃ b, Cover t (forks t + p) b := by
  induction h with
  | skip => exact ⟨_,.skip⟩
  | single b => exact ⟨_,.single b⟩
  | merge l r =>
    simp only [Valid] at ok
    exact ⟨true,allPaid _ (by simp only [Clear]; exact ⟨trivial,ok.2.2 trivial⟩)⟩
  | @split a l r i j _ _ ih jh =>
    simp only [Valid] at ok
    obtain ⟨u,x⟩ := ih ok.1
    obtain ⟨v,y⟩ := jh ok.2.1
    rw [show forks (fork a l r) + (i+j) =
        (forks l + i) + (forks r + j) + 1 by simp only [forks]; omega]
    exact ⟨_,.pay x y⟩

theorem equivalence (t : Tree) (ok : Valid t) (budget : Nat) :
    (∃ p, Plan t p ∧ p ≤ budget) ↔
    ∃ c b, Cover t c b ∧ c ≤ forks t + budget := by
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨b,g⟩ := encode h ok
    exact ⟨_,b,g,Nat.add_le_add_left e _⟩
  · rintro ⟨c,b,h,e⟩
    obtain ⟨p,g,u⟩ := decode h
    exact ⟨p,g,by omega⟩
end LinearMatroid.SlotMerge
