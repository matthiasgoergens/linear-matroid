import LinearMatroid.OrderedRowDefect
import LinearMatroid.AffineOrder

/-! First-difference positions and the coverage obstruction in AFFINE_ROWS.md. -/
namespace LinearMatroid.AffineRows
open OrderedRowDefect

def Leads (v : Nat → Bool) (j : Nat) :=
  v j = true ∧ ∀ i, i < j → v i = false

def parity (xs : List (Nat → Bool)) (i : Nat) :=
  xs.foldr (fun x b => x i ^^ b) false

theorem zeroAt (xs : List (Nat → Bool)) (i : Nat)
    (off : ∀ x ∈ xs, x i = false) : parity xs i = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp off
    change (x i ^^ parity xs i) = false
    rw [h,ih t]
    rfl

/-- Sort any nonempty selection of directions by increasing first
difference. Its xor is nonzero at the first chosen position. -/
theorem independent (x : Nat → Bool) (xs : List (Nat → Bool)) (i : Nat)
    (h : Leads x i) (later : ∀ y ∈ xs, ∃ j, i < j ∧ Leads y j) :
    parity (x::xs) i = true := by
  have e := zeroAt xs i (by
    intro y hy
    obtain ⟨j,lt,v⟩ := later y hy
    exact v.2 i lt)
  change (x i ^^ parity xs i) = true
  rw [e,h.1]
  rfl

/-- The order of a pair is preserved by keeping the leading differing
coordinate and any subsequence of the common prefix. -/
theorem retain (p : List Bool) (a b : Bool) (ne : a ≠ b)
    (u v : List Bool) :
    AffineOrder.before (p ++ a::u) (p ++ b::v) ↔ a = false := by
  induction p with
  | nil => cases a <;> cases b <;> simp_all [AffineOrder.before]
  | cons x p ih => cases x <;> simp [AffineOrder.before,ih]

theorem coverage (h losses : Nat → Nat) (c L q error : Nat) (pos : 1 ≤ c)
    (empty : h 0 = 0)
    (hall : ∀ i, i < L → losses (i+1) ≤ c * h i + q)
    (fair : ∀ i, i < L → h (i+1) ≤ 2 * losses (i+1) + error) :
    h L ≤ (2*c)^L * (2*q + error) := by
  have step (i : Nat) (lt : i < L) :
      h (i+1) ≤ 2*c * h i + (2*q + error) := by
    rw [Nat.mul_assoc]
    have := hall i lt
    have := fair i lt
    omega
  have := growth h (2*c) L (2*q + error) (by omega) step
  rw [empty,Nat.zero_add] at this
  omega
end LinearMatroid.AffineRows
