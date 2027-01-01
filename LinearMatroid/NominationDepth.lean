import Std

/-! Bounded branching limits how many pivots can give few distinct
next nominations. The tree suppresses columns constant on a node. -/
namespace LinearMatroid.NominationDepth

inductive Tree where
  | leaf
  | branch (children : List Tree)

def shallow : Nat → Tree → Nat
  | 0, _ => 0
  | _+1, .leaf => 1
  | h+1, .branch cs => (cs.map (shallow h)).sum

inductive Bounded (q : Nat) : Tree → Prop where
  | leaf : Bounded q .leaf
  | branch {cs : List Tree} (arity : cs.length ≤ q)
      (below : ∀ t ∈ cs, Bounded q t) : Bounded q (.branch cs)

theorem capacity (q : Nat) (pos : 1 ≤ q) (h : Nat) (t : Tree)
    (ok : Bounded q t) : shallow (h+1) t ≤ q^h := by
  induction h generalizing t with
  | zero =>
    cases ok with
    | leaf => simp [shallow]
    | branch arity below =>
      have zero (cs : List Tree) : (cs.map (shallow 0)).sum = 0 := by
        induction cs <;> simp_all [shallow]
      rw [shallow,zero]; omega
  | succ h ih =>
    cases ok with
    | leaf => simpa [shallow] using Nat.pow_le_pow_left pos (h+1)
    | @branch cs arity below =>
      have bound (l : List Tree) (good : ∀ a ∈ l, Bounded q a) :
          (l.map (shallow (h+1))).sum ≤ l.length * q^h := by
        induction l with
        | nil => simp
        | cons a l step =>
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
          rw [Nat.add_comm]
          exact Nat.add_le_add (step (by grind)) (ih a (by grind))
      rw [shallow,Nat.pow_succ,Nat.mul_comm (q^h)]
      exact Nat.le_trans (bound cs below) (Nat.mul_le_mul_right _ arity)

/-- Count outcomes on a common denominator. Except for a missing
representative or a shallow pivot, two rounds drop at least h rows. -/
theorem progress (p h m bad miss gain debt : Nat)
    (enough : 2 * bad ≤ m)
    (cover : h * m ≤ gain + debt + h * bad + h * miss) :
    p * h * m ≤ 2 * p * (gain + debt + h * miss) := by
  have h1 := Nat.mul_le_mul_left h enough
  rw [← Nat.mul_assoc,Nat.mul_comm h 2,Nat.mul_assoc] at h1
  have h2 : h*m ≤ 2*(gain + debt + h*miss) := by omega
  rw [Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
  exact Nat.mul_le_mul_left p h2

end LinearMatroid.NominationDepth
