import LinearMatroid.AmbiguousFlood
import LinearMatroid.Cover

namespace LinearMatroid.UnseenFlood
variable {α : Type}

/-- Compare the unseen neighbours at two visits. All previously
seen winners stay seen, and the edge prompting a subsequent visit
comes from a new winner. -/
theorem drops (A B : Mask α) (xs : List α) (sub : Sub B A)
    (hit : ∃ x ∈ xs, A x ∧ ¬ B x) :
    sizeOfMask B xs < sizeOfMask A xs := by
  have aux (ys : List α) : sizeOfMask B ys ≤ sizeOfMask A ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons y ys ih =>
      simp only [sizeOfMask,tally] at *
      specialize sub y
      split <;> split <;> first | omega | contradiction | grind
  induction xs with
  | nil => simp at hit
  | cons y ys ih =>
    have := aux ys
    simp only [List.mem_cons] at hit
    by_cases h : A y ∧ ¬ B y
    · simp only [sizeOfMask,tally, h.1, h.2, ite_true, ite_false] at *
      omega
    · have t : ∃ x ∈ ys, A x ∧ ¬ B x := by grind
      specialize ih t
      have hy := sub y
      simp only [sizeOfMask,tally] at *
      split <;> split <;> first | omega | grind

/-- The token is one plus the unseen count at the intended visit,
or zero for a sequence of negative answers. -/
theorem uniqueTest (k : Nat → Nat) (n : Nat)
    (dec : ∀ i j, i < j → j < n → k j < k i)
    (target : Option Nat) (i : Nat) (hi : i < n)
    (valid : ∀ j, target = some j → j < n) :
    (target.elim 0 (fun j => k j + 1) = k i + 1) ↔ target = some i := by
  cases target with
  | none => simp
  | some j =>
    have hj := valid j rfl
    simp
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := dec i j h hj; omega
    · simp [h]
    · have := dec j i h hi; omega

/-- Each admitted outsider immediately claims its unseen neighbours.
Disjointness is represented by pointwise unique ownership. -/
theorem budget (owned : α → α → Prop) (ys xs : List α) (nd : ys.Nodup)
    (one : ∀ x y z, owned y x → owned z x → y = z) :
    (ys.map (fun y => sizeOfMask (owned y) xs)).sum ≤ xs.length := by
  classical
  have zeros (us : List α) : (us.map (fun _ => (0 : Nat))).sum = 0 := by
    induction us <;> simp_all
  have localSum (us : List α) (hu : us.Nodup) (x : α) :
      (us.map (fun y => if owned y x then 1 else 0)).sum ≤ 1 := by
    induction us with
    | nil => simp
    | cons y us ih =>
      obtain ⟨out,h⟩ := List.nodup_cons.mp hu
      by_cases hy : owned y x
      · have zero : ∀ z ∈ us, ¬owned z x := by
          intro z hz hz'
          exact out ((one x y z hy hz').symm ▸ hz)
        have eq : us.map (fun z => if owned z x then 1 else 0) = us.map (fun _ => 0) :=
          List.map_congr_left fun z hz => by simp [zero z hz]
        simp [hy,eq,zeros]
      · simpa [hy] using ih h
  induction xs with
  | nil => simp [sizeOfMask,tally,zeros]
  | cons x xs ih =>
    have lim := localSum ys nd x
    have eq (us : List α) :
        (us.map (fun y => sizeOfMask (owned y) (x::xs))).sum =
        (us.map (fun y => if owned y x then 1 else 0)).sum +
        (us.map (fun y => sizeOfMask (owned y) xs)).sum := by
      induction us with
      | nil => simp
      | cons y us h =>
        simp only [List.map_cons,List.sum_cons] at *
        rw [h]
        simp only [sizeOfMask,tally]
        omega
    rw [eq,List.length_cons]
    omega

end LinearMatroid.UnseenFlood
