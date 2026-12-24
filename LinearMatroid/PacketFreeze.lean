import LinearMatroid.Taper

/-! Exact counting for the independent probe pass. A die has one hit
and b misses. Count all strings, without division or rounding. -/
namespace LinearMatroid.PacketFreeze

def hit (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (b+1)*hit b n + b^n

def two (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b*two b n + hit b n

theorem partition (b n : Nat) : hit b n + b^n = (b+1)^n := by
  induction n with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit, Nat.pow_succ', Nat.pow_succ', ← ih, Nat.mul_add, Nat.add_assoc,
        Nat.succ_mul b (b^n), Nat.add_comm (b^n)]

theorem missCharge (b n : Nat) : n*b^n ≤ b*hit b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hit, Nat.pow_succ', Nat.succ_mul, Nat.mul_left_comm n b, Nat.mul_add]
    have h := Nat.mul_le_mul_left b ih
    rw [Nat.succ_mul b (hit b n), Nat.mul_add b (b * hit b n)]
    omega

theorem doubleCharge (b n : Nat) : (b+1)*two b n ≤ n*hit b n := by
  induction n with
  | zero => simp [two]
  | succ n ih =>
    rw [two, hit, Nat.mul_add, Nat.mul_left_comm (b+1) b, Nat.succ_mul n,
        Nat.mul_add n, Nat.mul_left_comm n (b+1)]
    have h := Nat.mul_le_mul_left b ih
    rw [Nat.succ_mul b (n * hit b n)]
    omega

/-- For x clean losers on the left and d dirty winners on the right,
a prediction costs x on a miss times a double hit. An inversion saves
at least d on two hits on opposite sides. A fair coin halves guesses. -/
theorem pairCharge (b x d : Nat) :
    x*b^x * two b d ≤ d * (hit b x * hit b d) := by
  calc
    _ ≤ (b+1)*hit b x * two b d := Nat.mul_le_mul_right _
      (Nat.le_trans (missCharge b x) (Nat.mul_le_mul_right _ (by omega)))
    _ = hit b x * ((b+1)*two b d) := by rw [Nat.mul_comm (b+1) (hit b x), Nat.mul_assoc]
    _ ≤ hit b x * (d*hit b d) := Nat.mul_le_mul_left _ (doubleCharge b d)
    _ = _ := Nat.mul_left_comm _ _ _

/-- Freezing is charged just once, on exiting the active set.
Later flips on already frozen labels are irrelevant to this count. -/
theorem exitCharge (active rest held exact corrected fresh after : Nat)
    (split : active = rest + held + exact + corrected)
    (move : after ≤ rest + corrected + fresh) :
    after + held + exact ≤ active + fresh := by omega

theorem stable (active after absorbed fresh beforeDist afterDist : Nat)
    (live : after + absorbed ≤ active + fresh)
    (full : afterDist ≤ beforeDist + 2*fresh)
    (charge : 2*fresh ≤ absorbed) :
    afterDist + 2*after ≤ beforeDist + 2*active := by
  have := Taper.amortise active after absorbed fresh 0 beforeDist afterDist live full (by omega)
  omega

end LinearMatroid.PacketFreeze
