import LinearMatroid.DenseAssignment
import LinearMatroid.GapLocalization

/-! A cut-avoiding path through an assignment remains in one region.
Its marked steps are captured in the original reachability relation.
The auxiliary sparse graph and public price blocks need not coincide. -/
namespace LinearMatroid.AssignmentRegions
open DenseAssignment

variable {A B I : Type}
variable (G H : A → B → Prop) (f : B → A)
variable (a : A → I) (b : B → I)

def localEdges (i : I) (x : A) (j : B) := H x j ∧ a x = i ∧ b j = i

/-- Keep track of both incidences at each job, including the
edge that belongs to the old assignment. -/
inductive Inside : A → A → Prop
  | stay (x) : Inside x x
  | move {x y} (j : B) (ok : G x j) (left : a x = b j)
      (right : a (f j) = b j) (tail : Inside (f j) y) : Inside x y

theorem cleanWalk {x y} (w : Clean G H f x y) : Walk G f x y := by
  induction w with
  | stay => exact .stay _
  | move k e _ _ _ ih => exact .move k e ih

theorem localize {x y} (w : Inside G f a b x y) :
    a x = a y ∧ (marked G (localEdges H a b (a x)) f x y ∨ Clean G H f x y) := by
  induction w with
  | stay x => exact ⟨rfl,.inr (.stay x)⟩
  | @move x y j ok left right tail ih =>
    have eq := left.trans right.symm
    obtain ⟨endEq, rest⟩ := ih
    refine ⟨eq.trans endEq, ?_⟩
    rw [eq]
    rcases rest with ⟨u,k,l,e,r⟩ | clean
    · exact .inl ⟨u,k,.move j ok l,e,r⟩
    have walk := cleanWalk G H f clean
    by_cases h : H x j
    · exact .inl ⟨x,j,.stay x,⟨h,eq,right.symm⟩,walk⟩
    by_cases h' : H (f j) j
    · exact .inl ⟨f j,j,.move j ok (.stay _),⟨h',rfl,right.symm⟩,walk⟩
    exact .inr (.move j ok h h' clean)

theorem keep {x y} (w : Inside G f a b x y)
    (cell : A → A → Prop) (shortEdge : A → A → Prop)
    (covered : ∀ i, a x = i → a y = i → marked G (localEdges H a b i) f x y →
      cell x y)
    (short : Clean G H f x y → shortEdge x y) :
    cell x y ∨ shortEdge x y := by
  obtain ⟨e,h⟩ := localize G H f a b w
  exact Or.imp (covered _ rfl e.symm) short h

end LinearMatroid.AssignmentRegions
