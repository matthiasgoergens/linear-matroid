import LinearMatroid.MeldPotential
import LinearMatroid.GapCode

/-! Self-delimiting split messages for merging hidden monotone prices
with a growing set of thresholds. See ONLINE_MERGE.md. -/
namespace LinearMatroid.OnlineMerge
open GapCode MeldForest

def split (x y : Nat) : Bits :=
  let k := slots (min x y)
  decide (x ≤ y) :: (unary k ++ bits k (min x y))

theorem read (x y a b : Nat) (xs ys : Bits) (total : x+y = a+b)
    (eq : split x y ++ xs = split a b ++ ys) : x = a ∧ y = b ∧ xs = ys := by
  simp only [split,List.cons_append,List.cons.injEq,decide_eq_decide,List.append_assoc] at eq
  obtain ⟨e,r⟩ := unary_read _ _ _ _ eq.2
  have h : min x y < 2^(slots (min x y)) := Nat.lt_log2_self
  rw [e] at r h
  obtain ⟨u,v⟩ := bits_read _ _ _ _ _ h Nat.lt_log2_self r
  exact ⟨by omega,by omega,v⟩

def pot (x : Nat) := 2*(x+1).log2

theorem cost (x y : Nat) :
    (split x y).length + pot (x+y) ≤ pot x + pot y + 6 := by
  have n (k : Nat) : (unary k).length = k+1 := by induction k <;> simp [unary, *]
  simp only [split,List.length_cons,List.length_append,n,bits_len,pot]
  have := merge_log x y
  omega

/-- One growing list under any history of splits. Retain both lists
including empty lists. The three-list split is two binary splits. -/
inductive Ledger : Nat → Nat → Nat → Nat → Prop
  | stop (x : Nat) : Ledger x 0 0 0
  | insert {x a s c : Nat} (rest : Ledger (x+1) a s c) : Ledger x (a+1) s c
  | peel {x a b s t c d : Nat} (l : Ledger x a s c) (r : Ledger 1 b t d) :
    Ledger (x+1) (a+b) (s+t) (c+d)
  | fork {x y a b s t c d : Nat} (l : Ledger x a s c) (r : Ledger y b t d) :
    Ledger (x+y) (a+b) (s+t+1) ((split x y).length+c+d)

theorem totalCost {x a s c : Nat} (l : Ledger x a s c) :
    c + pot x ≤ 2*(x+a) + 6*s := by
  induction l with
  | stop x =>
    have : (x+1).log2 ≤ x := by
      apply Nat.le_of_lt_succ
      exact (Nat.log2_lt (by omega : x+1 ≠ 0)).mpr Nat.lt_two_pow_self
    unfold pot
    omega
  | @insert x a s c _ ih =>
    have := log_mono (by omega : x+1 ≤ x+1+1)
    unfold pot at *
    omega
  | @peel x a b s t c d _ _ l r =>
    have le : (x+1+1).log2 ≤ (x+1).log2 + 1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.log2_lt (by omega : x+1+1 ≠ 0)).mpr
      rw [Nat.pow_succ]
      have := Nat.lt_log2_self (n:=x+1)
      omega
    have one : pot 1 = 2 := by decide
    rw [one] at r
    unfold pot at *
    omega
  | @fork x y _ _ _ _ _ _ _ _ l r =>
    have := cost x y
    omega

/-- If two overlapping closed intervals do not nest strictly,
the current interval contains at least one previous endpoint. -/
theorem hit (a b l u p : Nat) (old : a ≤ p ∧ p ≤ b)
    (now : l ≤ p ∧ p ≤ u) (fail : ¬ (a < l ∧ u < b)) :
    (l ≤ a ∧ a ≤ u) ∨ (l ≤ b ∧ b ≤ u) := by omega

/-- The closest available predecessor or successor serves too. -/
theorem nearest (l u p z lo hi : Nat) (now : l ≤ p ∧ p ≤ u)
    (known : l ≤ z ∧ z ≤ u)
    (prev : z ≤ p → z ≤ lo ∧ lo ≤ p)
    (next : p < z → p < hi ∧ hi ≤ z) :
    (l ≤ lo ∧ lo ≤ u) ∨ (l ≤ hi ∧ hi ≤ u) := by omega

end LinearMatroid.OnlineMerge
