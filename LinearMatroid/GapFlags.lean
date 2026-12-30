import LinearMatroid.DateReplay
import LinearMatroid.ProjectionLift

/-! A summary discovered over one flag prefix contributes to every
later query. Bounds use only diminishing returns and rank equality. -/
namespace LinearMatroid.GapFlags
open LocalTimes LaminarScreen Freeze
variable {α : Type} {M : Rank α} (xs : List α) (full : ∀ x, x ∈ xs)
include full

/-- Z is the learned prefix before the gap, A is the full prefix
including the larger of the old and queried flag floors, Y the gap
demand, H the stored representatives. Their gain over Z is at least
the true gain over A. -/
theorem reuse {Z A H Y : Mask α} (inc : Sub Z A)
    (covered : ∀ y, Y y → spans M (join A H) y) :
    M.r (join A Y) + M.r Z ≤ M.r (join Z H) + M.r A := by
  have le := rankMono M xs full (U := join A Y) (V := join (join A H) Y)
    (fun _ a => a.imp_left Or.inl)
  change M.r (join A Y) ≤ M.r (fun z => join A H z ∨ Y z) at le
  rw [TreeSpans.absorbed xs full covered] at le
  have := dr M xs full inc H
  omega

/-- Rank comparison for one cut. Z and A include the query floor,
D is the union of old and query floors together with earlier keys.
Only the difference of the two true marginal ranks is unpaid. -/
theorem step {Z A D H Y : Mask α} (inc : Sub Z D)
    (covered : ∀ y, Y y → spans M (join D H) y)
    (debt extra : Nat) (old : M.r A ≤ M.r Z + debt)
    (dots : M.r (join A Y) + M.r D ≤ M.r A + M.r (join D Y) + extra) :
    M.r (join A Y) ≤ M.r (join Z H) + (debt + extra) := by
  have := reuse xs full inc covered
  omega

/-- A complete projected prefix can be replayed using just the cheap
winning rows. The separation equality is the cost of adding the
remaining winning rows over the full prefix. -/
theorem lift {W P Y H : Mask α} (pw : Sub P W) (sub : Sub H Y)
    (sep : M.r (join P Y) + M.r W ≤ M.r (join (join P Y) W) + M.r P)
    (proj : M.r (join W H) = M.r (join W Y)) :
    M.r (join P H) = M.r (join P Y) := by
  have eq (U : Mask α) : join (join P U) W = join W U := by
    funext z
    apply propext
    unfold join
    specialize pw z
    grind
  have a := ProjectionLift.gain_exact M xs full W P (join P Y) pw sep
    (join P H) (fun _ h => Or.inl h) (fun x e => e.imp_right (sub x))
  rw [eq] at a sep
  have := rankMono M xs full (U := join P H) (V := join P Y)
    (fun x e => e.imp_right (sub x))
  omega

end LinearMatroid.GapFlags
