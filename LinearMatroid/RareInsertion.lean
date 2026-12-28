import LinearMatroid.SlotPriority

/-! Lower bound for choosing a chain from a menu. Each bin contains an
unknown row, immediately to the right or left of its first anchor. -/
namespace LinearMatroid.RareInsertion

def key (i : Nat) (marked : Bool) := 4*i + (if marked then 2 else 0)
def left (i : Nat) := 4*i+1
def right (i : Nat) := 4*i+3

theorem fits (i j : Nat) (marked : Bool) :
    left j < key i marked ∧ key i marked < right j ↔ i = j ∧ marked = true := by
  cases marked <;> simp [left,right,key] <;> omega

theorem rows (i j : Nat) (a b : Bool) (ne : i ≠ j) :
    key i a < key j b ↔ i < j := by
  unfold key; split <;> split <;> omega

theorem outside (i j : Nat) (a : Bool) (ne : i ≠ j) :
    (key i a < left j ↔ i < j) ∧ (key i a < right j ↔ i ≤ j) := by
  unfold key left right; split <;> omega

/-- Accepted insertions cannot be wrong unless the chain has a hole at
the row or an anchor of the target bin. -/
theorem charge (i j : Nat) (a : Bool) (dropRow dropL dropR : Prop)
    (lo : ¬dropRow → ¬dropL → left j < key i a)
    (hi : ¬dropRow → ¬dropR → key i a < right j)
    (wrong : ¬(i = j ∧ a = true)) : dropRow ∨ dropL ∨ dropR := by
  have := fits i j a
  grind

/-- On the all-negative branch there are k distinct probes among b
places. If the mark is the jth probed position we pay at least j.
If it is missed we pay k. Sum over the b possible placements. -/
def triangular : Nat → Nat
  | 0 => 0
  | k+1 => triangular k + (k+1)

theorem twice (k : Nat) : 2 * triangular k = k * (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangular,Nat.mul_add,ih,Nat.succ_mul k (k+1+1),Nat.mul_add k (k+1) 1]
    omega

theorem probe (b k : Nat) (h : k ≤ b) :
    b * k ≤ 2 * (triangular k + (b-k)*k) := by
  rw [Nat.mul_add, twice, Nat.mul_add,
    show b * k = (b-k)*k + k*k from by rw [← Nat.add_mul, Nat.sub_add_cancel h]]
  omega

/-- The record of the addresses of q direct probes saves at least
t bits for each of the first m/2 probes when m ≥ 2^(t+1). -/
theorem saving (m q t : Nat) (h : 2^t ≤ m/2) :
    2^(t * min q (m/2)) * SlotTransfer.permutations (m-q) ≤
      SlotTransfer.permutations m := by
  have mono (i j : Nat) (ij : i ≤ j) :
      SlotTransfer.permutations i ≤ SlotTransfer.permutations j := by
    induction j with
    | zero => simp [show i = 0 by omega]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le ij with a|a
      · rw [a]; exact Nat.le_refl _
      · rw [SlotTransfer.permutations, Nat.succ_mul]
        have := ih (by omega)
        omega
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (mono _ _ (by
    exact Nat.sub_le_sub_left (Nat.min_le_left q (m/2)) m)))
    (SlotTransfer.factorialSaving m (min q (m/2)) (2^t) (by omega) (by omega))

end LinearMatroid.RareInsertion
