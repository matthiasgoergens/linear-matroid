import LinearMatroid.Freeze

/-! The connectivity budget is shared by lower and upper transfer
failures. Sets below are prefixes of the noncrossing labels. -/
namespace LinearMatroid.BracketLoss
open Freeze
variable {α : Type}

def gap (M : Rank α) (W A : Mask α) := M.r (join A W) - M.r A

theorem anti (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (W : Mask α) {A B : Mask α} (sub : Sub A B) :
    gap M W B ≤ gap M W A := by
  have := dr M xs full sub W
  unfold gap
  omega

/-- Both kinds of failure have a witness. For lower failure use
the first prefix, for upper failure the last prefix before x. -/
def Witness (M : Rank α) (W A B : Mask α) :=
  ∃ (S : Mask α) (x : α), Sub A S ∧ Sub (add x S) B ∧
    M.r S < M.r (add x S) ∧ ¬ M.r (join S W) < M.r (add x (join S W))

theorem drop (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (W A B : Mask α) (w : Witness M W A B) :
    gap M W B + 1 ≤ gap M W A := by
  obtain ⟨S,x,le,hi,free,blocked⟩ := w
  have l := anti M xs full W le
  have h := anti M xs full W hi
  have inc : M.r (add x S) ≤ M.r (join (add x S) W) := by
    have t := LocalOrder.total M (add x S) W xs
    rw [show LocalOrder.pool (add x S) W xs = join (add x S) W by
      funext i; simp [LocalOrder.pool,join,seen,full]] at t
    omega
  have e : join (add x S) W = add x (join S W) := by
    funext i; simp [join,add,or_assoc]
  unfold gap at *
  rw [e] at h inc
  omega

/-- Skip any number of unmarked labels between charged cells. -/
inductive Sweep (M : Rank α) (W : Mask α) : Mask α → Mask α → Nat → Prop where
  | rest {A B} : Sub A B → Sweep M W A B 0
  | hit {A B C D n} : Sub A B → Witness M W B C →
      Sweep M W C D n → Sweep M W A D (n+1)

theorem telescope (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (W A B : Mask α) (n : Nat) (s : Sweep M W A B n) :
    n + gap M W B ≤ gap M W A := by
  induction s with
  | rest h => simpa using anti M xs full W h
  | hit sub hit _ ih =>
    have := anti M xs full W sub
    have := drop M xs full W _ _ hit
    omega

theorem connectivity (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (W : Mask α) (n : Nat)
    (s : Sweep M W (fun _ => False) (fun i => ¬ W i) n) :
    n + M.r allItems ≤ M.r W + M.r (fun i => ¬ W i) := by
  have h := telescope M xs full W _ _ _ s
  have a : join (fun _ => False) W = W := by funext i; simp [join]
  have b : join (fun i => ¬ W i) W = allItems := by
    funext i; simp [join,allItems,Classical.or_iff_not_imp_left]
  unfold gap at h
  rw [a,b,M.zero] at h
  omega

end LinearMatroid.BracketLoss

namespace LinearMatroid.BracketLoss
open Freeze
variable {α : Type}

/-- A free/blocked pair of predecessor tests gives the sweep witness
whenever the missing predecessors are covered by W. -/
theorem locate (M : Rank α) (W A B S P Q : Mask α) (x : α)
    (pre : Sub A S) (post : Sub (add x S) B)
    (left : Sub S P) (right : Sub Q (join S W))
    (free : M.r P < M.r (add x P)) (blocked : ¬ M.r Q < M.r (add x Q)) :
    Witness M W A B :=
  ⟨S,x,pre,post,Rank.smaller left free,fun h => blocked (Rank.smaller right h)⟩

/-- Uncross the cuts from a deletion and a contraction via rank
submodularity on the two shores. I and U denote the intersection
and union with the contracted element placed on the union side. -/
theorem preserve (k r a ac b bc i ic u uc : Nat)
    (intersection : k + r ≤ i + ic) (union : k + r ≤ u + uc)
    (first : i + u ≤ a + b) (second : ic + uc ≤ ac + bc) :
    k + r ≤ a + ac ∨ k + r + 1 ≤ b + bc := by omega

/-- At termination two shores of size k and connectivity at least k
are both bases. -/
theorem terminal (k a b r : Nat) (small : a ≤ k) (other : b ≤ k)
    (high : k+r ≤ a+b) (l : a ≤ r) (h : b ≤ r) :
    a = k ∧ b = k ∧ r = k := by omega

end LinearMatroid.BracketLoss
