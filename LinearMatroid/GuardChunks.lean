import LinearMatroid.PriceBlocks

/-! Holding back a witness in a price block protects a previously
retired piece against all subsequent advanced orders. -/
namespace LinearMatroid.GuardChunks
open InversionMatch DotCells PriceBlocks
variable {α β : Type} {M : Rank α} {p q : Order α}

/-- In the orientation where the piece consists of losers, the
guard precedes the entire piece. -/
theorem protect {A : Supports M p} {block : α → β} (sep : Separated A block)
    {x y : α} (same : block x = block y) (lt : p.pos x < p.pos y)
    (advance : ∀ b, p.pos b < p.pos x → q.pos b < q.pos y)
    (guard : ¬win M p x) : ¬win M q y :=
  fun h => guard (transfer sep same lt advance h)

/-- Retire h once at least a quarter voted, using a donor beyond
two whole h-pieces. Losing all possible donors costs at least h. -/
theorem donor (a votes noise : Nat) (many : a ≤ 4*votes)
    (none : votes ≤ 2*(a/16) + noise) : a/16 ≤ noise := by omega

/-- At least one sixteenth of every large qualifying block retires,
up to rounding. Each proxy can use the retired labels of its own
polarity, but their combined capacity is paid only once. -/
theorem progress (n live next groups bad t primal dual eligible : Nat)
    (supply : n ≤ primal + dual + (n-live) + bad + 4*t)
    (subset : live ≤ n)
    (votes : 2*(primal+dual) ≤ live + 3*eligible)
    (retire : next ≤ live ∧ eligible ≤ 16*(live-next) + 15*groups) :
    48*next ≤ 47*live + 45*groups + 2*bad + 8*t := by omega

/-- If every round adds at most six exceptions' worth of unprotected
retirements, use a fixed floor for a whole epoch. -/
theorem epoch (m : Nat → Nat) (floor : Nat)
    (step : ∀ i, 48*m (i+1) ≤ 47*m i + floor)
    (j : Nat) :
    48^j * m j ≤ 47^j * m 0 + 48^j * floor := by
  induction j with
  | zero => simp
  | succ i ih =>
    have a := Nat.mul_le_mul_left (48^i) (step i)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_add] at *
    grind
end LinearMatroid.GuardChunks
