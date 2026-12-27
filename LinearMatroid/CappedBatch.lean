import Std

/-! A quadratic bill for a query is paid only if a coupled quarter
sample did not already reveal enough misses. -/
namespace LinearMatroid.CappedBatch

/-- Sums over the 4^k tapes, charging k^p if fewer than b hits occurred.
The three misses have identical continuations. -/
def bills : Nat → Nat → Nat × Nat × Nat
  | 0, 0 => (0,0,0)
  | 0, _+1 => (1,0,0)
  | _+1, 0 => (0,0,0)
  | k+1, b+1 =>
    let (a,x,y) := bills k b
    let (c,u,v) := bills k (b+1)
    (a+3*c, x+3*u+(a+3*c), y+3*v+2*(x+3*u)+(a+3*c))

theorem moments (k b : Nat) :
    let (a,x,y) := bills k b
    a ≤ 4^k ∧ x ≤ 4^k*(4*b) ∧ y ≤ 4^k*(16*b*b + 12*b) := by
  induction k generalizing b with
  | zero => cases b <;> simp [bills]
  | succ k ih =>
    cases b with
    | zero => simp [bills]
    | succ b =>
      have l := ih b
      have r := ih (b+1)
      simp only [bills,Nat.pow_succ]
      generalize bills k b = p at *
      generalize bills k (b+1) = q at *
      rcases p with ⟨a,x,y⟩
      rcases q with ⟨c,u,v⟩
      simp only at *
      refine ⟨by omega,?_,?_⟩ <;> grind

theorem capped (k t : Nat) :
    (bills k (t+1)).2.2 ≤ 4^k * (28*(t+1)^2) := by
  have h := moments k (t+1)
  generalize bills k (t+1) = p at *
  rcases p with ⟨a,x,y⟩
  simp only at *
  apply Nat.le_trans h.2.2
  apply Nat.mul_le_mul_left
  grind

end LinearMatroid.CappedBatch
