import LinearMatroid.AlternatingPeel

/-! Robust recovery and the sample bill for alternately peeled blocks. -/
namespace LinearMatroid.ErasedPeel

/-- Each block records the number of its deleted payloads and deleted
markers. A completely lost marker block costs its payload block once. -/
def cost (b : Nat) (p : Nat × Nat) : Nat :=
  if b ≤ p.2 then b else p.1

theorem erased (b : Nat) (blocks : List (Nat × Nat)) :
    (blocks.map (cost b)).sum ≤ (blocks.map Prod.fst).sum + (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,cost] at *
    split <;> omega

/-- A nonexceptional label in either of two compatible inputs
must belong to the very same block. Only surviving markers matter. -/
theorem unique (live : Nat → Prop) (i j : Nat) (hi : live i) (hj : live j)
    (same : ∀ l, live l → (i ≤ l ↔ j ≤ l)) : i = j :=
  Nat.le_antisymm ((same j hj).mpr (Nat.le_refl _)) ((same i hi).mp (Nat.le_refl _))

/-- Each payload prefix of a copy has a fixed number of accepted
payloads. With m untouched departments, the residual quota c differs
from half the remaining payload plus m*b by at most b (doubled).
z counts sampled markers in complete departments, f their total
sample nullity, and d counts sampled markers left in a spent one. -/
theorem slice (b n s z f d c q : Nat)
    (offset : 2*c = n+2*q ∨ 2*c+b = n+2*q)
    (spent : d ≤ b) (loss : f ≤ z) (x y : Int)
    (pay : x = 2*(s:Int)-n) (mark : y = (z:Int)-q) :
    2*((s:Int)+z+d+c - 2*((min c (s+(z-f)):Nat):Int)) ≤
      (x.natAbs:Int) + 2*(y.natAbs:Int) + 4*f + 3*b := by
  rcases Nat.le_total c (s+(z-f)) with h|h
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right h]; omega

/-- One intact department with its half-capacity quota. -/
theorem department (b s : Nat) (w : Int) (h : w = 2*(s:Int)-2*b) :
    2*((s:Int)-b).natAbs = w.natAbs ∧ s-b ≤ ((s:Int)-b).natAbs := by
  omega

/-- If the expected doubled absolute deviations of the payload and
all markers together are at most 2b each and each department's
expected nullity is at most t, then the slice has mean cost ≤ 6b.
All totals use a common denominator D. -/
theorem average (t b D X Y F H : Nat) (size : b = t*t)
    (payload : X ≤ 2*b*D) (markers : Y ≤ 2*b*D)
    (departments : F ≤ t*(t*D))
    (sum : 2*H ≤ X+Y+4*F+3*b*D) : H ≤ 6*b*D := by
  rw [← Nat.mul_assoc, ← size] at departments
  simp only [Nat.mul_assoc] at *
  omega

/-- Once a copy finishes, the excess goes back to zero. -/
theorem flat (done inside winners : Nat) (small : winners ≤ inside)
    (nonneg : inside ≤ 2*winners) :
    2*(done+winners) - (2*done+inside) ≤ inside := by omega

open SiblingOrder

theorem upperHalf (n i : Nat) : fact n * n^i ≤ fact (n+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc, fact]
    exact Nat.mul_le_mul ih (by omega)

/-- Keep the leading constant in log(t!) for the quarter threshold. -/
theorem permutations (m : Nat) :
    2^((m-2)*2^m) ≤ fact (2^m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have ex : (m+1-2)*2^(m+1) ≤ (m-2)*2^m + m*2^m := by
      rw [Nat.pow_succ, Nat.mul_comm (2^m) 2, ← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ex)
    rw [Nat.pow_add, Nat.pow_mul 2 m, Nat.pow_succ 2 m, Nat.mul_two]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ih) (upperHalf _ _)

end LinearMatroid.ErasedPeel
