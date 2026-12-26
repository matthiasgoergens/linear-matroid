import LinearMatroid.Freeze

/-! Mixed quotient and lift approximations. See RESOLUTION.md. -/
namespace LinearMatroid.Resolution
open Freeze LocalOrder
variable {α : Type}

def Below (Q M : Rank α) :=
  ∀ A B, Sub A B → Q.r B + M.r A ≤ M.r B + Q.r A

theorem includePick {Q M : Rank α} (h : Below Q M)
    {C A : Mask α} {x : α} {t : List α} (p : pick Q C A x t) :
    pick M C A x t := by
  have e := h (pool C A t) (add x (pool C A t)) (fun _ a => Or.inr a)
  exact ⟨p.1, by have := p.2; omega⟩

/-- Absolute rank loss persists even after both deletion and contraction. -/
theorem gap {Q M : Rank α} (h : Below Q M) (C A : Mask α) (xs : List α) :
    tally (pick M C A) xs + Q.r (fun _ => True) ≤
      tally (pick Q C A) xs + M.r (fun _ => True) := by
  have := total Q C A xs
  have := total M C A xs
  have := h (pool C A xs) (fun _ => True) (fun _ _ => trivial)
  have := h (fun _ => False) C (fun _ f => f.elim)
  have := Q.zero
  have := M.zero
  omega

/-- A local winner test for the direct sum of restrictions. -/
theorem block (M : Rank α) (B C A : Mask α) (x : α) (t : List α)
    (hx : B x) (p : pick M C A x t) :
    pick M (fun z => C z ∧ B z) (fun z => A z ∧ B z) x t := by
  exact ⟨⟨p.1,hx⟩, Rank.smaller (by simp only [Sub,pool,seen]; grind) p.2⟩

def delta (d : Nat) := (d+1)/2
def exponent (d : Nat) := d*d/4

theorem increment (d : Nat) : exponent (d+1) = exponent d + delta d := by
  unfold exponent delta
  rcases Nat.mod_two_eq_zero_or_one d with h|h
  · have e : d = 2*(d/2) := by omega
    conv => lhs; rw [e]
    conv => rhs; rw [e]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      ← Nat.mul_left_comm 2 (d/2) (d/2)]
    omega
  · have e : d = 2*(d/2)+1 := by omega
    conv => lhs; rw [e]
    conv => rhs; rw [e]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      ← Nat.mul_left_comm 2 (d/2) (d/2)]
    omega

def rate (d : Nat) := 2 ^ exponent d
def bill (d : Nat) := 2 ^ (exponent d + d + 2*delta d + 2)

/-- Clear denominators of the expected volume recurrence before applying.
u and v are consecutive volumes, k the per-call gap, all in common units. -/
theorem step (d u v k : Nat)
    (h : 2^(delta d+1)*v ≤ u + 2^(d+2*delta d+2)*k) :
    2*(rate (d+1)*v) ≤ rate d*u + bill d*k := by
  unfold rate bill
  rw [increment,show exponent d + d + 2*delta d + 2 =
    exponent d + (d+2*delta d+2) by omega, Nat.pow_add, Nat.pow_add]
  have e := Nat.mul_le_mul_left (2^exponent d) h
  rw [Nat.mul_add, Nat.pow_succ] at e
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e

theorem geometric (d : Nat) : 2 * bill d ≤ bill (d+1) := by
  unfold bill
  rw [Nat.mul_comm, ← Nat.pow_succ, increment]
  apply Nat.pow_le_pow_right (by decide)
  unfold delta
  omega

/-- The price for all omissions of a single job, up to the last one. -/
def paid : Nat → Nat
  | 0 => bill 0
  | d+1 => paid d + bill (d+1)

theorem ticket (d : Nat) : paid d ≤ rate d * 2^(2*d+4) := by
  have h : paid d ≤ 2 * bill d := by
    induction d with
    | zero => simp [paid]; omega
    | succ i ih => rw [paid]; have := geometric i; omega
  apply Nat.le_trans h
  unfold rate bill
  rw [Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold delta
  omega

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | d+1 => sum f d + f (d+1)

theorem ledger (v k : Nat → Nat) (D : Nat)
    (h : ∀ d, d < D → 2 * v (d+1) ≤ v d + k d) :
    sum v D + v D + k D ≤ 2*v 0 + sum k D := by
  induction D with
  | zero => simp [sum]; omega
  | succ d ih =>
    have := ih (fun i hi => h i (by omega))
    have := h d (by omega)
    rw [sum,sum]; omega

end LinearMatroid.Resolution

namespace LinearMatroid.Resolution

/-- Mixed two-sided errors use four children and the triangular schedule. -/
def tri : Nat → Nat
  | 0 => 0
  | d+1 => tri d + d

theorem triangle (d : Nat) : 2*tri d + d = d*d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [tri,Nat.mul_succ (d+1), Nat.succ_mul d d]; omega

theorem squareStep (d u v k : Nat)
    (h : 2^(d+1)*v ≤ u + 2^(4*d+4)*k) :
    2*(2^tri (d+1)*v) ≤ 2^tri d*u + 2^(tri d + (4*d+4))*k := by
  rw [tri,Nat.pow_add,Nat.pow_add]
  have e := Nat.mul_le_mul_left (2^tri d) h
  rw [Nat.mul_add,Nat.pow_succ] at e
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e

end LinearMatroid.Resolution
