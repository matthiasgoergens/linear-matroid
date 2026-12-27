import LinearMatroid.SealForest
import LinearMatroid.OnlineMerge

/-! Shared forest degree messages and fine grids in online merges. -/
namespace LinearMatroid.ForestLists
open SealForest OnlineMerge MeldForest

variable {α : Type}

/-- It suffices to record the depth at each endpoint of each edge.
At a node, retain occurrences at or below its depth on its labels. -/
def active (inside : α → Bool) (d : Nat) (p : α × Nat) : Bool :=
  inside p.1 && decide (d ≤ p.2)

def endsAt (inside : α → Bool) (d : Nat) (xs : List (α × Nat)) :=
  (xs.filter (active inside d)).map Prod.fst

theorem decode [DecidableEq α] (block : α → Nat) (V : List α)
    (nd : V.Nodup) (E F : List (α × α))
    (endsE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (endsF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (internal : ∀ e ∈ E, block e.1 = block e.2)
    (ordered : ∀ e ∈ F, block e.1 ≤ block e.2)
    (inside : α → Bool) (d : Nat) (l r l' r' : List (α × Nat))
    (hl : l.Perm l') (hr : r.Perm r')
    (lE : (E.map Prod.fst).Perm (endsAt inside d l))
    (rE : (E.map Prod.snd).Perm (endsAt inside d r))
    (lF : (F.map Prod.fst).Perm (endsAt inside d l'))
    (rF : (F.map Prod.snd).Perm (endsAt inside d r'))
    (acyclicE : Acyclic E)
    (spans : ∀ x ∈ V, ∀ y ∈ V, block x = block y → Reach E x y)
    (acyclicF : Acyclic F) :
    ∀ x ∈ V, ∀ y ∈ V, (Reach F x y ↔ block x = block y) := by
  have eq (a b : List (α × Nat)) (h : a.Perm b) :
      (endsAt inside d a).Perm (endsAt inside d b) :=
    (h.filter _).map _
  exact blocks_recovered block V nd E F endsE endsF internal ordered
    (lF.trans ((eq _ _ hl).symm.trans lE.symm))
    (rF.trans ((eq _ _ hr).symm.trans rE.symm)) acyclicE spans acyclicF

/-- Nonedges created by the list are sound too. The index of a loser
is a trigger no cheaper than any preceding winner's trigger. -/
theorem sound (date : Nat → Nat) (mono : ∀ i j, i ≤ j → date i ≤ date j)
    (i j x y : Nat) (forward : i ≤ j) (early : x < date i)
    (late : date j ≤ y) : x < y := by
  have := mono i j forward
  omega

/-- Scale the final potential by the number of points per grid. -/
theorem envelope (b x : Nat) :
    2^b * pot x ≤ 2^b * (2*b) + 2*x := by
  unfold pot
  by_cases h : (x+1).log2 ≤ b
  · exact Nat.le_trans (Nat.mul_le_mul_left (2^b) (Nat.mul_le_mul_left 2 h)) (Nat.le_add_right _ _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  have t := Nat.log2_self_le (show x+1 ≠ 0 by omega)
  rw [hk, Nat.pow_add] at t
  have v := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := k)) (show 0 < 2^b by exact Nat.pow_pos (by decide))
  rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (2^b) 2 k]
  omega


/-- A ledger in which even peeling a singleton counts as one split.
Use at most two threshold splits and two price splits per query. -/
inductive Trace : Nat → Nat → Nat → Nat → Prop
  | stop (x : Nat) : Trace x 0 0 0
  | insert {x a s c : Nat} (rest : Trace (x+1) a s c) : Trace x (a+1) s c
  | fork {x y a b s t c d : Nat} (l : Trace x a s c) (r : Trace y b t d) :
    Trace (x+y) (a+b) (s+t+1) ((OnlineMerge.split x y).length+c+d)

theorem scaled (k : Nat) {x a s c : Nat} (l : Trace x a s c) :
    2^k * (c + pot x) ≤ 2^k * (2*k*(s+1) + 6*s) + 2*(x+a) := by
  induction l with
  | stop x => simpa using envelope k x
  | @insert x a s c _ ih =>
    have t := Nat.mul_le_mul_left (2^k) (show c + pot x ≤ c + pot (x+1) by
      unfold pot
      have := log_mono (show x+1 ≤ x+1+1 by omega)
      omega)
    rw [show x+(a+1) = x+1+a by omega]
    omega
  | @fork x y a b s t c d _ _ l r =>
    have h := Nat.mul_le_mul_left (2^k) (OnlineMerge.cost x y)
    rw [show s+t+1+1 = (s+1)+(t+1) by omega]
    simp only [Nat.mul_add] at h l r ⊢
    omega

end LinearMatroid.ForestLists
