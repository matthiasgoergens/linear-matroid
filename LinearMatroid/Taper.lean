import Std

/-! A block voting for winners can straddle the reference cutoff.
Charge its fresh errors to the next block voting for winners.
Reverse and complement for losers. All masses use common denominators. -/
namespace LinearMatroid.Taper

theorem fullBlock (size unit opposite fresh absorbed : Nat)
    (long : unit ≤ 2*size) (vote : 16*opposite ≤ unit)
    (err : fresh ≤ opposite) (hit : size ≤ absorbed + opposite) :
    7*fresh ≤ absorbed ∧ 7*unit ≤ 16*absorbed := by omega

/-- Even if the crossing block is twice as likely to retire as its
neighbour, the neighbour pays for both blocks with slack. -/
theorem crossing (unit fresh nextFresh nextAbsorb w v : Nat)
    (vote : 16*fresh ≤ unit) (long : 7*unit ≤ 16*nextAbsorb)
    (next : 7*nextFresh ≤ nextAbsorb) (taper : w ≤ 2*v) :
    2*(w*fresh + v*nextFresh) ≤ v*nextAbsorb := by
  have a := Nat.mul_le_mul_right fresh taper
  rw [Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_left v vote
  have c := Nat.mul_le_mul_left v long
  have d := Nat.mul_le_mul_left v next
  rw [Nat.mul_left_comm] at b d
  rw [Nat.mul_left_comm, Nat.mul_left_comm v 16] at c
  omega

/-- Count only dirty bits still live. Retired dirty bits assigned the
true minor decision disappear. A changed decision can flip one live bit. -/
theorem step (dirty rest absorbed corrected fresh after : Nat)
    (split : dirty = rest + absorbed + corrected)
    (move : after ≤ rest + corrected + fresh) :
    after + absorbed ≤ dirty + fresh := by omega

/-- Track twice the live potential plus the distance of the full
provisional answer. All quantities can be summed over random tapes. -/
theorem amortise (dirty after absorbed fresh leak beforeDist afterDist : Nat)
    (live : after + absorbed ≤ dirty + fresh)
    (full : afterDist ≤ beforeDist + 2*fresh)
    (charge : 2*fresh ≤ absorbed + leak) :
    afterDist + 2*after ≤ beforeDist + 2*dirty + 2*leak := by omega

end LinearMatroid.Taper
