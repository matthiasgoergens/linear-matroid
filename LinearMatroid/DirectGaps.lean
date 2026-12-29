import LinearMatroid.CellClosing
import LinearMatroid.GapReplay

namespace LinearMatroid.DirectGaps

/-- Every within-cell component larger than the budget forces its entire
block to close on arrival. Its piece is exactly that component. -/
theorem immediate {α : Type} (component block piece : List α)
    (a : Nat) (inside : component.length ≤ block.length)
    (large : a < component.length)
    (fresh : a < block.length → piece = component) :
    a < block.length ∧ piece = component :=
  ⟨by omega, fresh (by omega)⟩

/-- A probe at the source's upper boundary and one at the target's
lower boundary suffice. The two tests may use different pivots. -/
theorem across {x y p q : Nat} (early : x < p) (ordered : p ≤ q)
    (late : q ≤ y) : x < y := by omega

/-- Expected number of unresolved labels, summed over stopping histories.
The omitted probability at each history is charged to its blank mass. -/
theorem stopped (states : List (Rat × Rat))
    (charge : ∀ t ∈ states, t.1 ≤ 2 * t.2) :
    (states.map Prod.fst).sum ≤ 2 * (states.map Prod.snd).sum := by
  induction states with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp charge
    specialize ih rest
    simp only [List.map_cons, List.sum_cons]
    grind

/-- One shared choice of depth for all m unresolved rows, regardless
of the much larger menu of 2^bits possible assignments. -/
theorem rows (m bits depth bad : Nat)
    (positive : 0 < depth)
    (budget : 1024 * (m + bits) ≤ depth * m)
    (unresolved : bad * depth ≤ m + bits) :
    1024 * bad ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [Nat.mul_left_comm, Nat.mul_comm depth bad]
  omega

/-- The public objective is q minus the projected comparison bill
in units of four times the local rate. -/
theorem score (h m bad rows q errors witness bill : Rat)
    (mass : 0 ≤ h) (larger : h ≤ 2 * rows)
    (charge : 4 * witness ≤ h)
    (publicBest : rows - bad - witness ≤ q - bill)
    (wrong : errors ≤ bad)
    (lost : 1024 * bad ≤ m) (omitted : m ≤ 2 * h) :
    h / 8 + m / 32 + 16 * errors + bill ≤ q := by grind

/-- On the local record, costs are measured in units of the record rate.
The projected solver consumes at most a tenth of its normalised bill. -/
theorem escape (h m q errors bill prep paid : Rat)
    (progress : h / 8 + m / 32 + 16 * errors + bill ≤ q)
    (record : 1735 * q ≤ 10000 * (prep + paid) + 20010 * errors)
    (rate : 10 * paid ≤ bill) (p : 0 ≤ paid) (e : 0 ≤ errors)
    (mass : 0 ≤ h) (holes : 0 ≤ m) :
    h + m + q + paid ≤ 256 * prep := by grind

/-- After refining cheap components, at most half their mass can
cost more than twice the old rate. Costs here are in old-rate units. -/
theorem refineMass (old new lost costly budget : Rat)
    (covered : old ≤ new + lost + costly)
    (slices : 2 * costly ≤ budget) (cap : budget ≤ old) :
    old ≤ 2 * (new + lost) := by grind

end LinearMatroid.DirectGaps
