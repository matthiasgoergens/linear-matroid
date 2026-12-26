import Std

/-! Hidden blockers in coordinate lines. -/
namespace LinearMatroid.AxisCover
variable {ι : Type}

structure Digit where
  level : Nat
  slot : Nat
  deriving DecidableEq

def Line (i : ι) (x y : ι → Digit) :=
  (x i).level = (y i).level ∧ ∀ j, j ≠ i → x j = y j

theorem unique {i j : ι} {x y : ι → Digit} (ne : x ≠ y)
    (a : Line i x y) (b : Line j x y) : i = j := by
  apply Classical.byContradiction
  intro diff
  apply ne
  funext k
  by_cases e : k = i
  · exact b.2 _ (e.symm ▸ diff)
  · exact a.2 _ e

def Lift (i : ι) (x y : ι → Digit) :=
  (y i).level = (x i).level + 1 ∧ ∀ j, j ≠ i → x j = y j

theorem lower {x y z : ι → Digit} {i j : ι}
    (a : Lift i x y) (b : Lift j x z) (ne : i ≠ j) :
    (z i).level < (y i).level := by
  rw [← b.2 i ne,a.1]
  omega

def height (x : ι → Digit) (is : List ι) :=
  (is.map fun i => (x i).level).sum

theorem triangular {x y : ι → Digit} {i : ι} (h : Lift i x y)
    (is : List ι) (mem : i ∈ is) : height x is < height y is := by
  have aux (js : List ι) : height x js ≤ height y js ∧
      (i ∈ js → height x js < height y js) := by
    induction js with
    | nil => simp [height]
    | cons j js ih =>
      change (x j).level + height x js ≤ (y j).level + height y js ∧
        (i ∈ j::js → (x j).level + height x js < (y j).level + height y js)
      by_cases e : j = i
      · subst j
        rw [h.1]
        omega
      · rw [h.2 j e]
        exact ⟨by omega,fun m => Nat.add_lt_add_left
          (ih.2 ((List.mem_cons.mp m).resolve_left (Ne.symm e))) _⟩
  exact (aux is).2 mem

/-- A report which sees at most one varying item is unchanged.
A direction lists its items from the requested end. -/
theorem hidden {α : Type} (before a b after : List α) (k : Nat)
    (h : k ≤ before.length ∨ a = b) :
    (before ++ a ++ after).take k = (before ++ b ++ after).take k := by
  rcases h with h|rfl
  · rw [List.append_assoc,List.append_assoc,
        List.take_append_of_le_length h,List.take_append_of_le_length h]
  · rfl

/-- One changed line is worth at most one extra nomination per
row, while an untouched line with its common first key present
can add only one distinct nomination outside the early set. -/
theorem lineBill (d distinct paid : Nat) (late hit : Bool)
    (cap : distinct ≤ 2*d)
    (quiet : late = false → hit = false → paid = 0 → distinct ≤ 1) :
    distinct ≤ 1 + 2*d*((if late then 1 else 0) + (if hit then 1 else 0) + paid) := by
  by_cases p : paid = 0
  · subst paid
    cases late <;> cases hit <;> simp_all <;> omega
  · have := Nat.mul_le_mul_left (2*d) (show 1 ≤
        (if late then 1 else 0) + (if hit then 1 else 0) + paid by omega)
    omega

/-- Numerical gap, with all averages scaled to integers.
The hit count here includes only exposed lines. -/
theorem gap (n nominations cost exposed : Nat)
    (success : 6*n + 64*2*cost ≤ 64*nominations)
    (bill : 8192*nominations ≤ 134*n + 8192*2*cost + 8192*2048*exposed) :
    n ≤ 64*2048*exposed := by omega

theorem adaptive (n nominations cost : Nat)
    (many : 4032*n ≤ 8192*nominations + 2*n)
    (small : 8192*cost ≤ 5*n) : 2*n + 5*96*cost ≤ 5*nominations := by omega

end LinearMatroid.AxisCover
