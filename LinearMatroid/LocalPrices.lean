import LinearMatroid.PriceBlocks
import LinearMatroid.UnorderedPrices

/-! A cheap covering row need not be identified. A histogram fixes
the owners, and an earlier covered target protects all incoming edges. -/
namespace LinearMatroid.LocalPrices
open InversionMatch DotCells
variable {α ι : Type} {M : Rank α} {p q : Order α}

/-- Feasible alternative owners with the right counts must agree,
even if generated from a different ordering of the rows. -/
theorem owners (xs : List α) (eligible : α → ι → Prop)
    (priority : ι → Nat) (f g : α → ι)
    (best : ∀ y ∈ xs, ∀ i, eligible y i → f y ≠ i → priority (f y) < priority i)
    (ok : ∀ y ∈ xs, eligible y (g y))
    (hist : (xs.map f).Perm (xs.map g)) : xs.map f = xs.map g :=
  UnorderedPrices.decode xs priority f g (fun y h => best y h _ (ok y h)) hist

/-- Every member of a fibre that beats its own cutoff works as a
lower witness for all targets in that fibre. No prefix assumption. -/
theorem witness (row : α → ι → Prop) (owner : α → ι)
    (cut : ι → Nat) (edge : α → α → Prop)
    (mem : ∀ y, row y (owner y))
    (least : ∀ z i, row z i → cut (owner z) ≤ cut i)
    (bound : ∀ b y, edge b y → ∀ i, row y i → p.pos b ≤ cut i)
    {b y z : α} (e : edge b y) (same : owner z = owner y)
    (covered : ∃ i, row z i ∧ cut i < p.pos z) : p.pos b < p.pos z := by
  obtain ⟨i,h,lt⟩ := covered
  have u := least z i h
  rw [same] at u
  exact Nat.lt_of_le_of_lt (Nat.le_trans (bound b y e _ (mem y)) u) lt

/-- Use only the surviving edges into a target. If all other edges
already respect the proxy order, a successful probe prevents a gain. -/
theorem protect (A : Supports M p) (key : α → Nat)
    (low : ∀ b, key b ≤ p.pos b)
    (sorted : ∀ b y, key b < key y → q.pos b < q.pos y)
    {y z : α} (lose : ¬ win M p y) (probe : p.pos z ≤ key y)
    (hit : ∀ b, A.s y b → q.pos b < q.pos y ∨ p.pos b < p.pos z) :
    ¬ win M q y := by
  intro gain
  obtain ⟨b,s,lt⟩ := PriceBlocks.inversion A lose gain
  have l := low b
  have h := hit b s
  have u := sorted b y
  omega

/-- The first h targets per owner are the only short rows. -/
theorem short (sizes : List Nat) (h : Nat) :
    (sizes.map (min h)).sum ≤ sizes.length * h := by
  induction sizes with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
/-- With p = 1/d and wrong bits ≤ v/d² the square bound,
multiplied through by d, is at most 4v. -/
theorem contraction (d v errors : Nat) (small : d*d*errors ≤ v) :
    2*v + (2*d*d - 2*d)*errors ≤ 4*v := by
  have h := Nat.mul_le_mul_right errors (Nat.sub_le (2*d*d) (2*d))
  rw [Nat.mul_assoc 2 d d, Nat.mul_assoc 2 (d*d) errors] at h
  rw [Nat.mul_assoc 2 d d]
  omega

/-- A depth-j recursion with at most four children gets a fixed
surcharge per node. The sum of those charges grows as 4^j. -/
theorem surcharge (cost : Nat → Nat) (fee : Nat)
    (start : cost 0 ≤ fee) (step : ∀ i, cost (i+1) ≤ fee + 4*cost i)
    (j : Nat) : 3*cost j + fee ≤ 4^(j+1)*fee := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Nat.pow_succ _ (j+1),Nat.mul_comm _ 4,Nat.mul_assoc]
    have h := step j
    omega
end LinearMatroid.LocalPrices
