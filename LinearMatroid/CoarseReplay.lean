import Std

/-! Rank correction for an adaptive chain from approximate sample cuts. -/
namespace LinearMatroid.CoarseReplay

variable {α β : Type}

def votes (pivots : List β) (side : α → β → Bool) (x : α) :=
  pivots.countP (side x)

def delta (pivots : List β) (p r : α → β → Bool) (x : α) :=
  (votes pivots p x - votes pivots r x) + (votes pivots r x - votes pivots p x)

theorem one (bs : List β) (p r : α → β → Bool) (x : α) :
    delta bs p r x ≤ bs.countP (fun b => p x b != r x b) := by
  induction bs with
  | nil => simp [delta,votes]
  | cons b bs ih =>
    simp only [delta,votes,List.countP_cons] at *
    cases hp : p x b <;> cases hr : r x b <;> simp <;> omega

/-- Corrections can cancel, and repeated cuts are permitted. -/
theorem budget (xs : List α) (bs : List β) (p r : α → β → Bool) (e : Nat)
    (err : ∀ b ∈ bs, xs.countP (fun x => p x b != r x b) ≤ e) :
    (xs.map (delta bs p r)).sum ≤ bs.length * e := by
  have aux (ys : List α) : (ys.map (delta bs p r)).sum ≤
      (bs.map (fun b => ys.countP (fun x => p x b != r x b))).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      have eq (ts : List β) :
          (ts.map (fun b => (x::ys).countP (fun y => p y b != r y b))).sum =
          ts.countP (fun b => p x b != r x b) +
          (ts.map (fun b => ys.countP (fun y => p y b != r y b))).sum := by
        induction ts with
        | nil => simp
        | cons b ts hi =>
          rw [List.map_cons,List.sum_cons,hi,List.map_cons,List.sum_cons,
            List.countP_cons,List.countP_cons]
          omega
      rw [eq,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (one bs p r x) ih
  apply Nat.le_trans (aux xs)
  clear aux
  induction bs with
  | nil => simp
  | cons b bs ih =>
    specialize ih (fun i hi => err i (by simp [hi]))
    have h := err b (by simp)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Recover the comparison at a pivot from the number of pivots strictly
before the sample label. Works also when the label is a pivot. -/
theorem read (left right : List β) (b : β) (p : α → β → Bool) (x : α)
    (early : p x b = true → ∀ a ∈ left, p x a = true)
    (late : p x b = false → ∀ a ∈ right, p x a = false) :
    left.length < votes (left ++ b::right) p x ↔ p x b = true := by
  unfold votes
  rw [List.countP_append,List.countP_cons]
  cases h : p x b with
  | false =>
    have z := List.countP_eq_zero.mpr (show ∀ a ∈ right, ¬ p x a = true from
      fun a ha => by simp [late h a ha])
    have u := List.countP_le_length (p := p x) (l := left)
    simp [z,u]
  | true =>
    have eq : left.countP (p x) = left.length := List.countP_eq_length.mpr (early h)
    simp [eq]

end LinearMatroid.CoarseReplay
