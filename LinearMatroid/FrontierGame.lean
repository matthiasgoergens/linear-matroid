import Std

/-! A legal move with no replies is a verified output. An unchecked
guess must never be represented as a move with no replies. -/
namespace LinearMatroid.FrontierGame

structure Game (S M : Type) where
  moves : S → List M
  replies : S → M → List S

variable {S M : Type} (g : Game S M)

/-- A controller can force a verified output within the horizon. -/
inductive Wins : Nat → S → Prop where
  | step {n s m} (legal : m ∈ g.moves s)
      (all : ∀ t ∈ g.replies s m, Wins n t) : Wins (n+1) s

/-- The entry to store at history s with the given remaining horizon. -/
def pick : Nat → S → Option M
  | 0, _ => none
  | n+1, s => (g.moves s).find? fun m =>
      (g.replies s m).all fun t => (pick n t).isSome

theorem succeeds (n : Nat) (s : S) :
    (pick g n s).isSome = true ↔ Wins g n s := by
  induction n generalizing s with
  | zero =>
    constructor
    · simp [pick]
    · intro h; cases h
  | succ n ih =>
    simp only [pick, List.isSome_find?, List.any_eq_true, List.all_eq_true, ih]
    constructor
    · rintro ⟨m, legal, all⟩
      exact .step legal all
    · rintro ⟨legal, all⟩
      exact ⟨_, legal, all⟩

/-- Every legal response leads to another populated entry. -/
theorem next {n s m} (h : pick g (n+1) s = some m) :
    m ∈ g.moves s ∧ ∀ t ∈ g.replies s m, (pick g n t).isSome = true := by
  rw [pick] at h
  have ok := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, List.all_eq_true.mp ok⟩

/-- Even if the game allows repeated states, no legal execution can
run out of fuel before reaching an output. -/
inductive Reach (n : Nat) (s : S) : Nat → S → Prop where
  | start : Reach n s n s
  | step {k t m u} (prev : Reach n s (k+1) t)
      (move : pick g (k+1) t = some m) (reply : u ∈ g.replies t m) :
      Reach n s k u

theorem safe {n s k t} (win : Wins g n s) (path : Reach g n s k t) :
    0 < k ∧ ∃ m ∈ g.moves t, pick g k t = some m := by
  have ok : (pick g k t).isSome = true := by
    induction path with
    | start => exact (succeeds g _ _).mpr win
    | step _ move reply _ => exact (next g move).2 _ reply
  cases k with
  | zero => simp [pick] at ok
  | succ k =>
    obtain ⟨m, h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨Nat.succ_pos _, m, (next g h).1, h⟩

end LinearMatroid.FrontierGame

namespace LinearMatroid.FrontierGame

/-- Set r = 2^k and L = r^3. A delete-min on at most L entries
has a logarithmic charge of at most 3k+1. -/
theorem logCharge (k : Nat) : 3*k + 1 ≤ 3 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have : 0 < 2^k := by exact Nat.pow_pos (by decide)
    omega

/-- m is the original edge count on a nontrivial connected input.
The first pass starts with v residual vertices. There are a extracts,
then b extracts in the final pass. Count scanned incidences to bound b. -/
theorem dense {k m v a b : Nat} (size : v * 2^k ≤ 4*m)
    (first : a ≤ v) (second : b * (2^k)^3 ≤ 2*m) :
    a * (3*k+1) + b * (2^k)^3 ≤ 14*m := by
  have := Nat.mul_le_mul first (logCharge k)
  rw [show v * (3*2^k) = 3*(v*2^k) by grind] at this
  omega

end LinearMatroid.FrontierGame
