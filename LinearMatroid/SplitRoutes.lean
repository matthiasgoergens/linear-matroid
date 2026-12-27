import LinearMatroid.PairTower

/-! Triangular cocircuit supports bound rank on arbitrary sets. -/
namespace LinearMatroid.SplitRoutes
open Classical PairTower
noncomputable section
variable {α σ : Type}

structure Slot (α : Type) where
  pivot : α
  support : Mask α

def triangular (M : Rank α) : List (Slot α) → Prop
  | [] => True
  | s :: rest => up M (fun y => ¬s.support y) s.pivot ∧
      (∀ t ∈ rest, ¬s.support t.pivot) ∧ triangular M rest

def touches (A : Mask α) (s : Slot α) := ∃ x, A x ∧ s.support x

theorem supportBound (M : Rank α) (A : Mask α) (ss : List (Slot α))
    (tri : triangular M ss) :
    M.r A + ss.length ≤
      M.r (put A (ss.map Slot.pivot)) + sizeOfMask (touches A) ss := by
  induction ss with
  | nil => simp [put,sizeOfMask,tally]
  | cons s ss ih =>
    obtain ⟨rise,avoid,tail⟩ := tri
    have h := ih tail
    let D := put A (ss.map Slot.pivot)
    have grow := M.step s.pivot D
    simp only [List.length_cons,List.map,put,sizeOfMask,tally] at *
    split
    · unfold D at grow; omega
    next miss =>
      have sub : Sub D (fun y => ¬s.support y) := by
        intro y hy
        have union (l : List α) : put A l y → A y ∨ y ∈ l := by
          induction l with
          | nil => exact Or.inl
          | cons a l recH =>
            intro f
            rcases f with e|v
            · exact .inr (List.mem_cons.mpr (.inl e))
            exact (recH v).imp_right (List.mem_cons_of_mem _)
        rcases union _ hy with a|b
        · exact fun v => miss ⟨y,a,v⟩
        obtain ⟨t,mem,eq⟩ := List.mem_map.mp b
        exact eq ▸ avoid t mem
      have r := Rank.smaller sub rise
      unfold D at r
      omega

theorem hall (M : Rank α) (A : Mask α) (ss : List (Slot α))
    (tri : triangular M ss) (cap : M.r (put A (ss.map Slot.pivot)) ≤ ss.length) :
    M.r A ≤ sizeOfMask (touches A) ss := by
  have := supportBound M A ss tri
  omega

theorem edgePivot (M : Rank α) (K : Mask α) (w i : α)
    (replaces : up M (add i K) w) (row : up M K i) :
    up M (add w K) i := by
  have := M.step w K
  unfold up at *
  rw [commute i w]
  omega

theorem flatPivot (M : Rank α) (D : Mask α) (i : α)
    (free : up M D i) (ground : List α) (full : ∀ x, x ∈ ground) :
    up M (fun y => ¬up M D y) i := by
  let blocked := fun y => ¬up M D y
  have aux (l : List α) : up M (put D (l.filter fun y => decide (blocked y))) i := by
    induction l with
    | nil => exact free
    | cons y l ih =>
      simp only [List.filter_cons]
      split
      next h =>
        have no : ¬up M (put D (l.filter fun z => decide (blocked z))) y :=
          fun v => (of_decide_eq_true h) (Rank.smaller (incl _ _) v)
        have := M.step y (add i (put D (l.filter fun z => decide (blocked z))))
        rw [put]
        unfold up at *
        rw [commute i y]
        omega
      exact ih
  apply Rank.smaller _ (aux ground)
  intro y hy
  have mem (l : List α) (v : y ∈ l) : put D l y := by
    induction l with
    | nil => simp at v
    | cons z l ih => exact (List.mem_cons.mp v).imp_right ih
  exact mem _ (List.mem_filter.mpr ⟨full y,decide_eq_true hy⟩)

/-- A cone list gains its full length over the labels avoiding the
cone. The list is written in reverse order of adding the pivots. -/
def gains (M : Rank α) (Z : Mask α) : List α → Prop
  | [] => True
  | i :: rest => up M (put Z rest) i ∧ gains M Z rest

theorem fullGain (M : Rank α) (Z : Mask α) (l : List α) (h : gains M Z l) :
    M.r (put Z l) = M.r Z + l.length := by
  induction l with
  | nil => simp [put]
  | cons x t ih =>
    have g := ih h.2
    have u := h.1
    have := M.step x (put Z t)
    unfold up at u
    rw [put,List.length_cons]
    omega

/-- D is the larger mask specific to a block. This composes the
local rank tests into a certificate for the whole reachable cone. -/
theorem extend (M : Rank α) (Z D : Mask α) (l : List α) (x : α)
    (earlier : Sub (put Z l) D) (test : up M D x) (old : gains M Z l) :
    gains M Z (x::l) :=
  ⟨Rank.smaller earlier test,old⟩

theorem coneWin [DecidableEq α] (M : Rank α) (Z A : Mask α) (x : α) (l t : List α)
    (ok : gains M Z l) (mem : x ∈ l) (keep : A x)
    (avoid : Sub (seen A t) (put Z (l.erase x))) :
    takeItem M A x t := by
  refine ⟨keep,Rank.smaller avoid ?_⟩
  have remove (s : List α) (m : x ∈ s) :
      put Z s = add x (put Z (s.erase x)) := by
    induction s with
    | nil => simp at m
    | cons a s ih =>
      by_cases e : a = x
      · subst a; simp [put]
      rw [List.erase_cons_tail (by simpa using e),put,put,ih ((List.mem_cons.mp m).resolve_left (Ne.symm e)),
        commute]
  have budget (s : List α) : M.r (put Z s) ≤ M.r Z + s.length := by
    induction s with
    | nil => simp [put]
    | cons a s ih =>
      have := M.step a (put Z s)
      rw [put,List.length_cons]
      omega
  have eq := fullGain M Z l ok
  rw [remove l mem] at eq
  have := budget (l.erase x)
  have := List.length_erase_of_mem mem
  have := List.length_pos_of_mem mem
  omega

/-- True outsiders survive restriction, so count them together
with all certified pivots of the restricted instance. -/
theorem error (M : Rank α) (A Y I : Mask α) (l : List α)
    (outsiders : ∀ x, ¬Y x → A x) (inside : Sub I Y)
    (good : ∀ x t, (∃ pre, l = pre ++ x :: t) → I x → takeItem M A x t)
    (cap : Nat) (bound : M.r (seen A l) ≤ cap) :
    tally (fun x t => ¬Y x ∧ takeItem M allItems x t) l + sizeOfMask I l ≤ cap := by
  apply Nat.le_trans _ bound
  rw [← greedy_rank]
  clear bound
  induction l with
  | nil => simp [sizeOfMask,tally]
  | cons x t ih =>
    have ih := ih (fun y u ⟨p,e⟩ => good y u ⟨x::p,by simp [e]⟩)
    have a := good x t ⟨[],rfl⟩
    have b := inside x
    have c : ¬Y x → takeItem M allItems x t → takeItem M A x t :=
      fun no => restrict_take (fun _ _ => trivial) (outsiders x no)
    simp only [sizeOfMask,tally] at *
    split <;> split <;> split <;> grind

end
end LinearMatroid.SplitRoutes

namespace LinearMatroid.SplitRoutes
open PairTower
variable {α : Type}

/-- Adding a list gains at least as much over a smaller mask. -/
theorem listMarginal (M : Rank α) (A B : Mask α) (sub : Sub A B) (l : List α) :
    M.r (put B l) + M.r A ≤ M.r (put A l) + M.r B := by
  have nested (s : List α) : Sub (put A s) (put B s) := by
    induction s with
    | nil => exact sub
    | cons x t ih => exact fun y e => Or.imp id (ih y) e
  induction l with
  | nil => simp [put,Nat.add_comm]
  | cons x t ih =>
    have := M.diminish x _ _ (nested t)
    rw [put,put]
    omega

/-- In a topological block the later basis rows L gain their full
length even over the span of all coordinates through that block.
Consequently the predicted columns have exactly their diagonal gain. -/
theorem diagonalGain (M : Rank α) (P X C : Mask α) (L : List α)
    (earlier : Sub P C) (supported : Sub X C)
    (basis : M.r (put C L) = M.r C + L.length) :
    M.r X + M.r (put P L) = M.r P + M.r (put X L) := by
  have bound (A : Mask α) (s : List α) : M.r (put A s) ≤ M.r A + s.length := by
    induction s with
    | nil => simp [put]
    | cons x t ih =>
      have := M.step x (put A t)
      rw [put,List.length_cons]
      omega
  have := listMarginal M P C earlier L
  have := listMarginal M X C supported L
  have := bound P L
  have := bound X L
  omega

end LinearMatroid.SplitRoutes
