import Std

/-!
The directed search problem for a serial symmetric exchange. A state can be
a pair of exchanged subsets, and a step adds one row and one column while
preserving feasibility. The caller supplies the list of all legal successors.
This file checks the graph argument independently of the representation
and of the test for a basis.
-/
namespace LinearMatroid.Gabow

variable {α : Type} (next : α → List α)

/-- A legal sequence of exactly n steps. -/
inductive Walk : Nat → α → α → Prop where
  | stop (x : α) : Walk 0 x x
  | step {n : Nat} {x y z : α} : y ∈ next x → Walk n y z → Walk (n+1) x z

def Reaches (x y : α) : Prop := ∃ n, Walk next n x y

/-- An independently checkable negative certificate. Duplicates are harmless. -/
def Cut (s t : α) (xs : List α) : Prop :=
  s ∈ xs ∧ t ∉ xs ∧ ∀ x ∈ xs, ∀ y ∈ next x, y ∈ xs

variable {next} {n : Nat} {s t : α} {xs : List α}

theorem walk_snoc {u : α} (p : Walk next n s t) (edge : u ∈ next t) :
    Walk next (n+1) s u := by
  induction p with
  | stop => exact .step edge (.stop _)
  | step e _ ih => exact .step e (ih edge)

theorem cut_sound (h : Cut next s t xs) : ¬ Reaches next s t := by
  obtain ⟨hstart, hend, closed⟩ := h
  rintro ⟨m, p⟩
  apply hend
  clear hend
  induction p with
  | stop => exact hstart
  | step e _ ih => exact ih (closed _ hstart _ e)

/-- In a finite universe, all reachable states themselves form a certificate
whenever the target is unreachable. -/
theorem cut_iff (states : List α) (cover : ∀ x, x ∈ states) :
    (∃ ys, Cut next s t ys) ↔ ¬ Reaches next s t := by
  classical
  constructor
  · rintro ⟨ys,h⟩
    exact cut_sound h
  · intro no
    let ys := states.filter (fun x => decide (Reaches next s x))
    have mem (x) : x ∈ ys ↔ Reaches next s x := by simp [ys, cover x]
    refine ⟨ys, (mem s).mpr ⟨0, .stop _⟩, fun h => no ((mem t).mp h), ?_⟩
    intro x hx y e
    obtain ⟨m,p⟩ := (mem x).mp hx
    exact (mem y).mpr ⟨m+1, walk_snoc p e⟩

section Computable
variable [DecidableEq α]

def checkCut (next : α → List α) (s t : α) (ys : List α) : Bool :=
  decide (s ∈ ys) && decide (t ∉ ys) &&
    ys.all (fun x => (next x).all (fun y => decide (y ∈ ys)))

theorem checkCut_iff : checkCut next s t xs = true ↔ Cut next s t xs := by
  simp [checkCut, Cut, and_assoc]

/-- A simple exhaustive search, with no memoisation. -/
def search (next : α → List α) (target : α) : Nat → α → Bool
  | 0, x => decide (x = target)
  | depth+1, x => (next x).any (search next target depth)

theorem search_iff : search next t n s = true ↔ Walk next n s t := by
  induction n generalizing s with
  | zero =>
    simp only [search, decide_eq_true_eq]
    constructor
    · rintro rfl; exact .stop _
    · intro p; cases p; rfl
  | succ m ih =>
    simp only [search, List.any_eq_true]
    constructor
    · rintro ⟨y,e,h⟩
      exact .step e (ih.mp h)
    · intro p
      cases p with
      | step e q => exact ⟨_,e,ih.mpr q⟩

/-- For exchange states the number of already exchanged rows gives a level.
Hence the prescribed depth suffices even to decide unrestricted reachability. -/
theorem graded_search_iff (level : α → Nat)
    (inc : ∀ x, ∀ y ∈ next x, level y = level x + 1) :
    search next t (level t - level s) s = true ↔ Reaches next s t := by
  rw [search_iff]
  constructor
  · exact fun p => ⟨_,p⟩
  · rintro ⟨m,p⟩
    have h : level t = level s + m := by
      induction p with
      | stop => rfl
      | step e _ ih => rw [ih, inc _ _ e]; omega
    have depth : level t - level s = m := by omega
    rwa [depth]

end Computable
end LinearMatroid.Gabow
