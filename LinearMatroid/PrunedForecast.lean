import LinearMatroid.ReverseForecast

/-! An irregular address tree. A step (d,j) in reverse reveal order
gets d prefix bits for free and must supply the suffix up to depth j. -/
namespace LinearMatroid.PrunedForecast

abbrev Step := Nat × Nat

def live (k : Nat) (s : Step) : Bool := decide (k ≤ s.2)
def paid (k : Nat) (s : Step) : Bool := decide (s.1 < k ∧ k ≤ s.2)

/-- At every skipped level the remaining population is below threshold.
The threshold can vary arbitrarily between levels. -/
def Schedule (cap : Nat → Nat) : List Step → Prop
  | [] => True
  | s :: t => (∀ k, paid k s → ((s :: t).filter (live k)).length ≤ cap k) ∧ Schedule cap t

theorem level (cap : Nat → Nat) (k : Nat) (xs : List Step) (h : Schedule cap xs) :
    (xs.filter (paid k)).length ≤ cap k := by
  induction xs with
  | nil => simp
  | cons s t ih =>
    rw [Schedule] at h
    by_cases e : paid k s
    · refine Nat.le_trans ?_ (h.1 k e)
      generalize s :: t = ys
      clear ih h e
      induction ys with
      | nil => simp
      | cons x ys ih =>
        simp only [List.filter_cons,paid,live,decide_eq_true_eq] at *
        split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · simpa [List.filter,e] using ih h.2

def bill (xs : List Step) (D : Nat) :=
  (xs.map fun s => min D s.2 - s.1).sum

theorem next (xs : List Step) (D : Nat) :
    bill xs (D+1) = bill xs D + (xs.filter (paid (D+1))).length := by
  induction xs with
  | nil => simp [bill]
  | cons s t ih =>
    simp only [bill,List.map_cons,List.sum_cons] at *
    rw [List.filter_cons]
    split <;> simp_all only [paid,decide_eq_true_eq,List.length_cons] <;> omega

theorem budget (cap : Nat → Nat) (xs : List Step) (D : Nat) (h : Schedule cap xs) :
    bill xs D ≤ ((List.range D).map fun i => cap (i+1)).sum := by
  induction D with
  | zero => clear h; induction xs <;> simp_all [bill]
  | succ D ih =>
    rw [next,List.range_succ,List.map_append,List.sum_append]
    simpa using Nat.add_le_add ih (level cap (D+1) xs h)

end LinearMatroid.PrunedForecast

namespace LinearMatroid.PrunedForecast
open Classical LocalOrder ReverseForecast
noncomputable section
variable {α : Type}

/-- All stopped labels agree with the scan. Hence their discrepancy
can be dropped from the RHS of the simultaneous forecast bound. -/
theorem activeCharge (M : Rank α) (S T A : Mask α) (b : α → Nat)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (within : ∀ x t, (∃ s, xs = s ++ x::t) → ∀ y ∈ t, y ≠ x ∧ b y ≤ b x)
    (earlier : ∀ x t, (∃ s, xs = s ++ x::t) → ∀ y, b y < b x → y ∈ t)
    (stop : ∀ x t, (∃ s, xs = s ++ x::t) → ¬ A x →
      (S x ↔ takeItem M allItems x t)) :
    sizeOfMask (charged M S T b) xs ≤
    tally (fun x t => A x ∧ ¬ (S x ↔ takeItem M allItems x t)) xs := by
  apply Nat.le_trans (simultaneous M S T b xs full within earlier)
  suffices ∀ l : List α, (∃ s, xs = s ++ l) →
      err S (takeItem M allItems) l ≤
      tally (fun x t => A x ∧ ¬ (S x ↔ takeItem M allItems x t)) l from this xs ⟨[],rfl⟩
  intro l
  induction l with
  | nil => intro; exact Nat.le_refl _
  | cons x t ih =>
    rintro ⟨s,e⟩
    specialize ih ⟨s++[x], by simp [e]⟩
    have := stop x t ⟨s,e⟩
    simp only [err,tally] at *
    grind

end
end LinearMatroid.PrunedForecast
