import LinearMatroid.JointPrice

/-! A pool on the target half of a graph transcript must pass the
non-neighbour tests. Greedy lists elsewhere use the cheaper tail. -/
namespace LinearMatroid.GraphPools
open Freeze
variable {α : Type}

/-- All earlier targets of a potentially winning i are non-neighbours. -/
def allowed (H : Mask α) (edge : α → α → Prop) (i : α) : Mask α :=
  fun j => H j ∧ j ≠ i ∧ ¬ edge i j

def fits (Q : Rank α) (H : Mask α) (edge : α → α → Prop) :=
  ∀ i, H i → Q.r (allowed H edge i) < Q.r (add i (allowed H edge i))

theorem test (Q : Rank α) (H : Mask α) (edge : α → α → Prop) :
    fits Q H edge ↔
    ∀ i, H i → ∀ S, Sub S (allowed H edge i) → Q.r S < Q.r (add i S) := by
  constructor
  · exact fun h i hi _ hs => Rank.smaller hs (h i hi)
  exact fun h i hi => h i hi _ (fun _ a => a)

/-- In the extremal order put every source except i first. If i's
source is absent, all selected sources are already contracted. -/
theorem contractTest (Q : Rank α) (B H : Mask α) (edge : α → α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (forced : ∀ i, H i →
      Q.r (join B (allowed H edge i)) < Q.r (add i (join B (allowed H edge i))))
    (i : α) (hi : H i) (S : Mask α) (hs : Sub S (allowed H edge i)) :
    Q.r (join B S) - Q.r B < Q.r (join B (add i S)) - Q.r B := by
  have h : Sub (join B S) (join B (allowed H edge i)) :=
    fun x w => Or.imp id (hs x) w
  have := Rank.smaller h (forced i hi)
  have eq : join B (add i S) = add i (join B S) := by
    funext x; simp [join,add,or_left_comm]
  rw [eq]
  have base : Q.r B ≤ Q.r (join B S) := by
    have eq : LocalOrder.pool B S xs = join B S := by
      funext x; simp [LocalOrder.pool,seen,full,join]
    have := LocalOrder.total Q B S xs
    rw [eq] at this
    omega
  omega

/-- Each child block has integral cost at least w. The five summed
supermodularity inequalities are those of JointPrice.pentagon. -/
def cost : Nat → Nat
  | 0 => 1
  | j+1 => (5*cost j+1)/2

theorem step (j A B C E F G W : Nat) (children : 5*cost j ≤ W)
    (diag : 2*A ≤ C) (pay : C + W ≤ E)
    (edges : 2*B ≤ E+A) (triples : 2*E ≤ F+B)
    (last : F + W ≤ 5*G) : cost (j+1) ≤ G := by
  have := JointPrice.pentagon A B C E F G W diag pay edges triples last
  rw [cost]
  omega

/-- Allocate disjoint adjacent pairs of slots with sufficient incidence
at all five vertices, using exactly the rounded cost. -/
theorem pairing (w : Nat) :
    ∃ a b c d e : Nat, a+b+c+d+e = (5*w+1)/2 ∧
      w ≤ e+a ∧ w ≤ a+b ∧ w ≤ b+c ∧ w ≤ c+d ∧ w ≤ d+e := by
  have cases : w = 2*(w/2) ∨ w = 2*(w/2)+1 := by omega
  rcases cases with h|h <;> exact ⟨(w+1)/2,w/2,(w+1)/2,w/2,(w+1)/2,by omega⟩

theorem mixed (copies b h rank : Nat)
    (remaining : 25*copies ≤ h+2*b)
    (bound : h ≤ 2*(rank-b)+10*copies) (base : b ≤ rank) :
    15*copies ≤ 2*rank ∧ 299*(25*copies) + 25*copies ≤ 1000*rank := by
  omega

theorem twoLevels : cost 2 = 8 ∧ cost 1 = 3 := by decide

/-- At rank at most two the non-neighbour pairs on a seven-cycle
must have rank one. The distance-two pairs force parallelism around
the cycle. Input masks are nonempty since their first vertex wins. -/
theorem parallelStep (Q : Rank α) (x y z : α)
    (yn : Q.r (fun i => i = y) = 1)
    (xy : Q.r (add x (fun i => i = y)) = 1)
    (yz : Q.r (add z (fun i => i = y)) = 1) :
    Q.r (add x (fun i => i = z)) ≤ 1 := by
  have := Q.diminish x (fun i => i = y) (add z (fun i => i = y))
    (fun _ h => Or.inr h)
  have h := Q.step y (add x (fun i => i = z))
  rw [show add y (add x (fun i => i = z)) = add x (add z (fun i => i = y)) by
    funext i; simp [add]; grind] at h
  omega

theorem seven (h cost : Nat) (size : h ≤ 7)
    (empty : cost = 0 → h = 0) (clique : cost = 1 → h ≤ 3)
    (cycle : h = 7 → 3 ≤ cost) : h ≤ 3*cost ∧ h ≤ 2*cost+2 := by omega

theorem anyPool (h b size cost : Nat) (cover : size ≤ h+2*b)
    (localBound : h ≤ 3*(cost-b)) (base : b ≤ cost) :
    size ≤ 3*cost := by omega

theorem sevenHalf (t h b cost : Nat) (cover : 7*t ≤ h+2*b)
    (localBound : h ≤ 2*(cost-b)+2*t) (base : b ≤ cost) :
    5*t ≤ 2*cost := by omega

def blocks (M : Rank α) (D : α → Mask α) (i j : α) :=
  let S := join (D i) (add j (D j))
  M.r (add i S) ≤ M.r S

theorem selfMinimum (M : Rank α) (D : α → Mask α) (w : α → Nat)
    (known : ∀ i j, D i j → w j < w i) (i j : α)
    (win : M.r (fun x => w x < w i) < M.r (add i (fun x => w x < w i)))
    (edge : blocks M D i j) (distinct : w i ≠ w j) : w i < w j := by
  by_cases h : w j < w i
  · have sub : Sub (join (D i) (add j (D j))) (fun x => w x < w i) := by
      rintro x (a | rfl | a)
      · exact known i x a
      · exact h
      exact Nat.lt_trans (known j x a) h
    exact False.elim (Nat.not_lt_of_le edge (Rank.smaller sub win))
  omega

end LinearMatroid.GraphPools
