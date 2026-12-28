import Std

/-! A ternary reveal tree for constraints on a comparison transcript.
A fork asks whether a candidate requires true, false or neither.
Leaves carry unnormalised prior mass. -/
namespace LinearMatroid.ExchangeScore
variable {α : Type}

inductive Tree (α : Type) where
  | leaf (w : Rat) (pos : 0 ≤ w)
  | fork (i : α) (yes no free : Tree α)

def mass : Tree α → Rat
  | .leaf w _ => w
  | .fork _ y n f => mass y + mass n + mass f

theorem nonneg (t : Tree α) : 0 ≤ mass t := by
  induction t <;> simp only [mass] <;> grind

/-- Multiply each surviving constrained path by the reciprocal
probability of its direction among the two constrained children. -/
def surviving (answer : α → Bool) : Tree α → Rat
  | .leaf w _ => w
  | .fork i y n f =>
    (if answer i then (mass y + mass n) / mass y * surviving answer y
     else (mass y + mass n) / mass n * surviving answer n) + surviving answer f

theorem scale (s m total : Rat) (le : s ≤ m) (pos : 0 ≤ m) (large : 0 ≤ total) :
    total / m * s ≤ total := by
  by_cases z : m = 0
  · rw [z, Rat.div_def, Rat.inv_zero]
    grind
  have mp : 0 < m := by grind
  have eq : total / m * m = total := Rat.div_mul_cancel z
  have d : 0 ≤ total / m := by
    by_cases hn : total / m < 0
    · have := Rat.mul_pos (show 0 < -(total / m) by grind) mp
      grind
    grind
  have h := Rat.mul_nonneg d (show 0 ≤ m-s by grind)
  grind

theorem budget (answer : α → Bool) (t : Tree α) :
    surviving answer t ≤ mass t := by
  induction t with
  | leaf w p => simp [surviving,mass]
  | fork i y n f hy hn hf =>
    have a := nonneg y
    have b := nonneg n
    have h : 0 ≤ mass y + mass n := by grind
    have := scale _ _ _ hy a h
    have := scale _ _ _ hn b h
    rw [surviving,mass]
    split <;> grind

end LinearMatroid.ExchangeScore
