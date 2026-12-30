import LinearMatroid.DirectedRounding

/-! Integer exchange at a prescribed endpoint, and midpoint replay.
All set sums use integer coordinates in the same units as the rank cap. -/
namespace LinearMatroid.QuarterReplay
open Classical
noncomputable section
variable {α : Type}

def mass (xs : List α) (c : α → Int) (A : Mask α) :=
  (xs.map fun i => if A i then c i else 0).sum

def meet (A B : Mask α) : Mask α := fun i => A i ∧ B i
def join (A B : Mask α) : Mask α := fun i => A i ∨ B i
def diff (A B : Mask α) : Mask α := fun i => A i ∧ ¬B i

theorem split (xs : List α) (c : α → Int) (A B : Mask α) :
    mass xs c A = mass xs c (meet A B) + mass xs c (diff A B) ∧
    mass xs c (join A B) = mass xs c B + mass xs c (diff A B) := by
  unfold mass meet diff join
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases a : A i <;> by_cases b : B i <;> simp [a,b] <;> omega

theorem compare (xs : List α) (c g : α → Int) (A : Mask α)
    (le : ∀ i, A i → c i ≤ g i) :
    mass xs c A ≤ mass xs g A ∧
    (∀ i ∈ xs, A i → c i < g i → mass xs c A < mass xs g A) := by
  unfold mass
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have step : (if A z then c z else 0) ≤ (if A z then g z else 0) := by
      split <;> first | exact le _ ‹_› | omega
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro i mem a h
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [a]; omega
    · have := ih.2 i tail a h
      omega

structure Caps (α : Type) where
  xs : List α
  full : ∀ i, i ∈ xs
  r : Mask α → Int
  sub : ∀ A B, r (meet A B) + r (join A B) ≤ r A + r B

namespace Caps
variable (M : Caps α)
def tight (c : α → Int) (A : Mask α) := mass M.xs c A = M.r A
def base (c : α → Int) := (∀ A, mass M.xs c A ≤ M.r A) ∧
  M.tight c (fun _ => True) ∧ M.tight c (fun _ => False)

theorem lattice {c : α → Int} (h : M.base c) (A B : Mask α)
    (a : M.tight c A) (b : M.tight c B) :
    M.tight c (meet A B) ∧ M.tight c (join A B) := by
  have := M.sub A B
  have := split M.xs c A B
  have := h.1 (meet A B)
  have := h.1 (join A B)
  unfold tight at *
  omega

def permits (c : α → Int) (y x : α) :=
  ∀ A, M.tight c A → A x → A y

/-- Refine a tight difference to leave only symmetric exchange partners. -/
theorem refineCuts {c g : α → Int} (hc : M.base c) (hg : M.base g)
    (x : α) (ys : List α) :
    ∃ A B, M.tight c A ∧ M.tight g B ∧ diff A B x ∧
      ∀ y ∈ ys, diff A B y → M.permits c y x ∧ M.permits g x y := by
  induction ys with
  | nil => exact ⟨_,_,hc.2.1,hg.2.2,⟨trivial,id⟩,by simp⟩
  | cons y ys ih =>
    obtain ⟨A,B,a,b,hx,h⟩ := ih
    by_cases d : M.permits c y x
    · by_cases e : M.permits g x y
      · refine ⟨A,B,a,b,hx,?_⟩
        intro z mem hz
        rcases List.mem_cons.mp mem with rfl | m
        · exact ⟨d,e⟩
        · exact h z m hz
      · unfold permits at e
        obtain ⟨U,u,huy,hux⟩ : ∃ U, M.tight g U ∧ U y ∧ ¬U x := by grind
        refine ⟨A,join B U,a,(M.lattice hg B U b u).2,
          ⟨hx.1,fun j => j.elim hx.2 hux⟩,?_⟩
        intro z mem hz
        rcases List.mem_cons.mp mem with rfl | m
        · exact False.elim (hz.2 (Or.inr huy))
        · exact h z m ⟨hz.1,fun f => hz.2 (Or.inl f)⟩
    · unfold permits at d
      obtain ⟨U,u,hux,huy⟩ : ∃ U, M.tight c U ∧ U x ∧ ¬U y := by grind
      refine ⟨meet A U,B,(M.lattice hc A U a u).1,b,⟨⟨hx.1,hux⟩,hx.2⟩,?_⟩
      intro z mem hz
      rcases List.mem_cons.mp mem with rfl | m
      · exact False.elim (huy hz.1.2)
      · exact h z m ⟨hz.1.1,hz.2⟩

theorem partner {c g : α → Int} (hc : M.base c) (hg : M.base g)
    (x : α) (down : c x < g x) :
    ∃ y, g y < c y ∧ M.permits c y x ∧ M.permits g x y := by
  obtain ⟨A,B,a,b,hx,h⟩ := M.refineCuts hc hg x M.xs
  apply Classical.byContradiction
  intro bad
  have le (i : α) (hi : diff A B i) : c i ≤ g i :=
    Int.le_of_not_gt fun gt => bad ⟨i,gt,h i (M.full i) hi⟩
  have := (compare M.xs c g _ le).2 x (M.full x) hx down
  have := split M.xs c A B
  have := split M.xs g A B
  have := M.sub A B
  have := hc.1 (meet A B)
  have := hg.1 (join A B)
  unfold tight at a b
  omega

end Caps

/-- Work one cut at a time in slack units. a, b, d are the slacks
of the start, the current virtual point and the target. A positive
change in mass consumes slack. In the physical midpoints the unit
is halved again. -/
theorem replay (a b d change : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (small : -1 ≤ change ∧ change ≤ 1)
    (start : a = 0 → b = 0 ∧ d = 0)
    (forward : b = 0 → change ≤ 0)
    (backward : d = 0 → 0 ≤ change) :
    0 ≤ b-change ∧ (a = 0 → b-change = 0) ∧
    (a+b = 0 → change = 0) ∧ (d+b = 0 → change = 0) ∧
    0 ≤ a+b-change ∧ 0 ≤ a+b+change ∧
    0 ≤ d+b-change ∧ 0 ≤ d+b+change := by omega

/-- The current virtual point, target and live-mask invariant imply
that the two endpoints are retired by this unit move. -/
theorem endpoints (x y gx gy : Int)
    (hx : x = gx ∨ x = 1) (hy : y = gy ∨ y = 1)
    (bx : gx = 0 ∨ gx = 2) (by' : gy = 0 ∨ gy = 2)
    (up : x < gx) (down : gy < y) :
    x = 1 ∧ y = 1 ∧ x+1 = gx ∧ y-1 = gy ∧
    (gx+x)+1 = 4 ∧ (gy+y)-1 = 0 := by omega

/-- In doubled units, one unresolved extra pair gives a full unit
of room on every set separating two live original endpoints.
n is the number of original labels in the set, c their doubled mass,
r their rank and R the original rank. -/
theorem spare (n c r R a b : Int) (box : c < 2*n)
    (quota : c ≤ 2*r) (outside : c < 2*R)
    (first : 0 ≤ a ∧ a ≤ 1) (last : 0 ≤ b ∧ b ≤ 1) :
    c+a+b+1 ≤ 2 * min (R+1) (min (n+a+b) (1+r+b)) := by omega

/-- The last comparison can always put the full unit at the
cheap extra label. Starting from half on both, either endpoint
can receive the available half unit. -/
theorem finish (n c r R a b : Int) (box : c ≤ 2*n)
    (quota : c ≤ 2*r) (total : c ≤ 2*R)
    (first : 0 ≤ a ∧ a ≤ 1) (last : 0 ≤ b ∧ b ≤ 1) :
    c+2*a ≤ 2 * min (R+1) (min (n+a+b) (1+r+b)) ∧
    c+2*b ≤ 2 * min (R+1) (min (n+a+b) (1+r+b)) := by omega

end
end LinearMatroid.QuarterReplay
