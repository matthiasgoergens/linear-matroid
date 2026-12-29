import Std

/-! Reveal a thinning coin only on edges that still have free endpoints.
One head and q tails. A free miss costs one, a match costs q+1.
Red edges consume a centre on a match. Grey edges consume an edge
allowance regardless of the outcome. -/
namespace LinearMatroid.ThinCover

inductive Game : Nat → Nat → Nat → Type where
  | stop {k w n} : Game k w n
  | red {k w n} (yes : Game k w n) (no : Game (k+1) w n) :
      Game (k+1) w (n+1)
  | grey {k w n} (yes no : Game k w n) : Game k (w+1) (n+1)

/-- Sum of q+1 times the number of matches plus the number of
free misses, over all tapes (including unused suffixes). -/
def total (q : Nat) {k w n} : Game k w n → Nat
  | .stop => 0
  | @Game.red _ _ h yes no =>
      total q yes + q * total q no + (2*q+1)*(q+1)^h
  | @Game.grey _ _ h yes no =>
      total q yes + q * total q no + (2*q+1)*(q+1)^h

theorem charge (q : Nat) {k w n} (g : Game k w n) :
    total q g ≤ 2*((q+1)*k+w)*(q+1)^n := by
  induction g with
  | stop => simp [total]
  | @red k w n yes no a b =>
    have u := Nat.mul_le_mul_left q b
    have t := Nat.zero_le ((q+1)^n)
    rw [total,Nat.pow_succ]
    grind
  | @grey k w n yes no a b =>
    have u := Nat.mul_le_mul_left q b
    have t := Nat.zero_le ((q+1)^n)
    rw [total,Nat.pow_succ]
    grind

end LinearMatroid.ThinCover
