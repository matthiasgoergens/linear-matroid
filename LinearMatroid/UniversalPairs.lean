import LinearMatroid.StoppedPrices

/-! Finite parts of choosing a matching against a mixture of rank tests.
The separating hyperplane argument and the Gaussian estimate are external. -/
namespace LinearMatroid.UniversalPairs
open GaussianCut
variable {α β : Type}

def cut (S : α → Bool) (p : α × α) : Rat :=
  if S p.1 = S p.2 then 0 else 1

def dist (rows : List β) (w : β → Rat) (mask : β → α → Bool) (p : α × α) :=
  sm rows (fun i => w i * cut (mask i) p)

theorem factor (xs : List α) (c : Rat) (f : α → Rat) :
    sm xs (fun x => c * f x) = c * sm xs f := by
  induction xs <;> simp_all [sm] <;> grind

theorem crossing (rows : List β) (w : β → Rat) (mask : β → α → Bool)
    (pairs : List (α × α)) :
    sm rows (fun i => w i * sm pairs (cut (mask i))) =
      sm pairs (dist rows w mask) := by
  induction rows with
  | nil => exact (sm_zero pairs).symm
  | cons i rows ih =>
    change w i * sm pairs (cut (mask i)) + sm rows _ =
      sm pairs (fun p => w i * cut (mask i) p + dist rows w mask p)
    rw [sm_add,factor,ih]

theorem cheap (pairs : List (α × α)) (d : α × α → Rat) (t : Rat)
    (lo : ∀ p ∈ pairs, d p ≤ t) :
    sm pairs d ≤ pairs.length * t := by
  induction pairs with
  | nil => simp [sm] <;> grind
  | cons p ps ih =>
    have a := lo p (by simp)
    have b := ih (fun q m => lo q (by simp [m]))
    simp only [sm,List.map_cons,List.sum_cons,List.length_cons] at *
    grind

/-- Use d-m+1 in the denominator, including when m=d. -/
theorem response (rows : List β) (w : β → Rat) (mask : β → α → Bool)
    (legal : List (α × α) → Prop) (d m : Nat) (budget : Rat)
    (weak : ∀ t : Rat, 0 < t → ∃ ps : List (α × α), legal ps ∧
      (∀ p ∈ ps, dist rows w mask p < t) ∧
      ((d : Rat) - ps.length) * t ≤ budget)
    (trim : ∀ ps, legal ps → m ≤ ps.length →
      legal (ps.take m)) (t : Rat) (pos : 0 < t)
    (big : budget < ((d : Rat) - m + 1) * t) :
    ∃ ps, legal ps ∧ ps.length = m ∧
      sm rows (fun i => w i * sm ps (cut (mask i))) ≤ m * t := by
  obtain ⟨ps,l,h,b⟩ := weak t pos
  have le : m ≤ ps.length := by
    apply Classical.byContradiction
    intro fail
    have j : (ps.length : Rat) + 1 ≤ m := by
      exact_mod_cast (show ps.length + 1 ≤ m by omega)
    have := Rat.mul_nonneg (show 0 ≤ (m : Rat) - ps.length - 1 by grind)
      (Rat.le_of_lt pos)
    grind
  have len : (ps.take m).length = m := by simp [List.length_take,le]
  refine ⟨ps.take m,trim ps l le,len,?_⟩
  rw [crossing]
  have u := cheap (ps.take m) (dist rows w mask) t
    (fun p k => Rat.le_of_lt (h p (List.mem_of_mem_take k)))
  rw [len] at u
  exact u

end LinearMatroid.UniversalPairs

namespace LinearMatroid.UniversalPairs

/-- The singleton noise budget is one unit per vertex of a cover,
even if a vertex occurs in many close pairs. -/
theorem charge (d b : Nat) (lt : b < d) (a L F ref total : Rat)
    (ha : 0 < a) (start : a*d - L*F/2 ≤ ref) (cmp : ref ≤ total)
    (upper : total ≤ a*b + a/2) :
    a * ((d : Rat)-b) ≤ L*F := by
  have u : (b : Rat)+1 ≤ d := by exact_mod_cast lt
  have := Rat.mul_nonneg (Rat.le_of_lt ha) (show 0 ≤ (d : Rat)-b-1 by grind)
  grind

theorem variance (x y : Rat) (unit : x-y = 0 ∨ x-y = 1 ∨ x-y = -1) :
    4 * (((x - (x+y)/2)^2 + (y - (x+y)/2)^2)/2) =
    (if x = y then 0 else 1) := by
  split <;> grind

end LinearMatroid.UniversalPairs
