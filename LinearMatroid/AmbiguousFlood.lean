import LinearMatroid.Flood

namespace LinearMatroid.AmbiguousFlood

/-- Bucket straddles the trigger test. -/
def Amb (lo hi t : Nat) : Prop := lo < t ∧ t ≤ hi

/-- The decoder uses advice only on straddling intervals. -/
theorem decideEdge (lo hi slot t : Nat) (inside answer : Prop)
    (l : lo ≤ slot) (h : slot ≤ hi) (rule : inside ↔ slot < t)
    (advice : Amb lo hi t → (answer ↔ inside)) :
    (hi < t ∨ (Amb lo hi t ∧ answer)) ↔ inside := by
  unfold Amb at *
  grind

/-- One earlier ambiguous crossing implies that the last crossing
test also straddles. Internal ambiguity needs the upper test. -/
theorem charge (lo hi slot t last own : Nat) (inside : Prop)
    (amb : Amb lo hi t) (h : slot ≤ hi)
    (internal : inside → t = own)
    (external : ¬inside → t ≤ last ∧ last ≤ slot) :
    Amb lo hi last ∨ Amb lo hi own := by
  unfold Amb at *
  grind

/-- A fuel counter for the first positive ambiguous test, or zero
when all are negative. -/
def token : List Bool → Nat
  | [] => 0
  | true :: _ => 1
  | false :: xs => match token xs with
    | 0 => 0
    | n+1 => n+2

def advance : Nat → Nat
  | 0 => 0
  | n+1 => n

theorem readToken (x : Bool) (xs : List Bool) :
    (token (x::xs) = 1 ↔ x = true) ∧
    (x = false → advance (token (x::xs)) = token xs) ∧
    token (x::xs) ≤ xs.length + 1 := by
  have bound (ys : List Bool) : token ys ≤ ys.length := by
    induction ys with
    | nil => simp [token]
    | cons y ys ih =>
      cases y <;> simp only [token,List.length_cons]
      · split <;> omega
      · omega
  have b := bound (x::xs)
  simp only [List.length_cons] at b
  refine ⟨?_, ?_, b⟩
  · cases x <;> simp [token]
    split <;> omega
  · rintro rfl
    simp only [token]
    split <;> simp_all [advance]

/-- Multiply the previous population inequality by the contraction
factor at each step. -/
theorem accelerate (r : Nat → Nat) (k q D V : Nat)
    (init : r 0 ≤ V)
    (step : ∀ i, i < k → 2*q*r (i+1) ≤ q*D + r i)
    (pos : 0 < q) :
    q^k * r k ≤ q^k * D + V := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    specialize ih (fun i hi => step i (by omega))
    have a := Nat.mul_le_mul_left (q^k) (step k (by omega))
    have b := Nat.mul_le_mul_right D (Nat.pow_le_pow_right pos (show k ≤ k+1 by omega))
    rw [Nat.mul_add,← Nat.mul_assoc _ q D, ← Nat.pow_succ,← Nat.mul_assoc, Nat.mul_left_comm _ 2 q,
        ← Nat.pow_succ, Nat.mul_assoc 2] at a
    change q^(k+1) * r (k+1) ≤ q^(k+1) * D + V
    change 2 * (q^(k+1) * r (k+1)) ≤ q^(k+1) * D + q^k * r k at a
    change q^k * D ≤ q^(k+1) * D at b
    omega

end LinearMatroid.AmbiguousFlood
