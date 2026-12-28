import LinearMatroid.LocalOrder

/-! A binary partition tree with a price at every vertex and a distinguished
subset of its leaves. Prices are measured in units clearing the density
constant. A large vertex may pay a flat fee instead of its whole size. -/
namespace LinearMatroid.MenuBarrier

inductive Tree where
  | leaf (price : Nat) (marked : Bool)
  | fork (price : Nat) (left right : Tree)

open Tree

def mass : Tree → Nat
  | leaf _ b => if b then 1 else 0
  | fork _ l r => mass l + mass r

def bill : Tree → Nat
  | leaf p _ => p
  | fork p l r => p + bill l + bill r

/-- Each fork either carries few marks, pays per mark, or pays a flat fee. -/
def valid (M F : Nat) : Tree → Prop
  | leaf _ _ => True
  | fork p l r => valid M F l ∧ valid M F r ∧
      (mass l + mass r ≤ M ∨ mass l + mass r ≤ p ∨ F ≤ p)

private theorem expBound (t : Nat) : t ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have := Nat.two_pow_pos t
    rw [Nat.pow_succ]
    omega

theorem charge (M F : Nat) (pos : 1 ≤ M) (T : Tree) (ok : valid M F T)
    (t : Nat) (budget : M * 2^t ≤ F) :
    t * mass T ≤ bill T + M * 2^t := by
  induction T generalizing t with
  | leaf p b =>
    have a := expBound t
    have := Nat.mul_le_mul_right (2^t) pos
    cases b <;> simp [bill,mass] <;> omega
  | fork p l r il ir =>
    obtain ⟨hl,hr,h⟩ := ok
    simp only [bill,mass,Nat.mul_add]
    rcases h with small | paid | flat
    · have a := expBound t
      have e := Nat.mul_le_mul a small
      rw [Nat.mul_add, Nat.mul_comm _ M] at e
      omega
    · cases t with
      | zero => simp
      | succ t =>
        rw [Nat.pow_succ, ← Nat.mul_assoc] at budget ⊢
        have := il hl t (by omega)
        have := ir hr t (by omega)
        rw [Nat.succ_mul, Nat.succ_mul]
        omega
    · have := il hl t budget
      have := ir hr t budget
      omega

end LinearMatroid.MenuBarrier
