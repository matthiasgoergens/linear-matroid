import Std

/-! Unit-quota corrections via marker elements, and rank-one flow rows. -/
namespace LinearMatroid.QuotaFrame

/-- In the extended primal, at full input all markers are present
and all auxiliaries span their hidden copies. Taking the dual cancels
the visible basis size and the number of retained markers. -/
theorem marker (basis removed h marked z overlap gain : Int) :
    removed+marked +
      (basis-removed + gain + (h-marked) + overlap - z) - basis =
    h-z + overlap + gain := by omega

/-- A marker set P alone has rank |P|. The value at Z=H is |P|. -/
theorem independent (h p z overlap : Int) (subset : p-overlap ≤ h-z) :
    p ≤ h-z + overlap := by omega

/-- At Z=H−P the cost of adding a column with zero local gain
outside P cannot exceed the marker rank. -/
theorem support (h p z gain : Int) (choice : z = h-p) (zero : gain = 0) :
    h-z + gain = p := by omega

/-- Contracting an essential pivot of support at most two removes
one slot from a neighbour and introduces at most one other. -/
theorem pivot (old pivotSize next : Nat)
    (a : old ≤ 2) (b : pivotSize ≤ 2)
    (bound : next ≤ (old-1)+(pivotSize-1)) : next ≤ 2 := by omega

/-- In one nomination round every active coordinate chooses one
winner and a chosen occurrence can appear at most twice. -/
theorem halve (rank active chosen after : Nat)
    (span : rank ≤ active) (charge : active ≤ 2*chosen)
    (contract : after + chosen = rank) : 2*after ≤ rank := by omega

/-- A rank-one row on the endpoints, less quota on its head,
is exactly the outgoing directed cut indicator. -/
theorem arc (a b : Bool) :
    ((if a || b then 1 else 0) : Int) - (if b then 1 else 0) =
      (if a && !b then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- Minimising a row-node side gives a rank-one cost, even with
several tails on the source side. -/
theorem row (tails : Nat) : min tails 1 = if tails = 0 then 0 else 1 := by
  split <;> omega

/-- A fixed source flow changes each cut capacity by its value. -/
theorem residual (cap outFlow inFlow value : Int)
    (balance : outFlow-inFlow = value) :
    cap-outFlow+inFlow = cap-value := by omega

end LinearMatroid.QuotaFrame
