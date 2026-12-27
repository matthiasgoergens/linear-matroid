import LinearMatroid.PortalFlood
import LinearMatroid.ClockRebase

namespace LinearMatroid.GroupPortal
open PortalFlood
variable {α : Type}

/-- After the two counts, expand from the recovered bad keys and all
their predecessors. A predecessor may itself have incoming edges.
Check every good vertex in the expansion, even a seed. -/
theorem closed (block : α → Nat) (j : Nat) (edge : α → α → Prop)
    (bad early found pred : α → Prop)
    (marked : ∀ y, found y ↔ block y = j ∧ bad y)
    (parents : ∀ x, pred x ↔ ∃ y, found y ∧ edge x y)
    (second : ∀ x, pred x → block x = j)
    (safe : ∀ x y, edge x y → ¬bad y → early y → block x = block y)
    (A : α → Prop)
    (build : A = Grow (fun x y => edge x y ∧ ¬bad y ∧ early y)
      (fun x => found x ∨ pred x))
    (check : ∀ y, A y → ¬bad y → early y) :
    (∀ y, A y → block y = j) ∧ (∀ x y, edge x y → A y → A x) := by
  subst A
  have insideA := inside block j (fun x y => edge x y ∧ ¬bad y ∧ early y)
    (fun x => found x ∨ pred x) (fun x y h => safe x y h.1 h.2.1 h.2.2)
    (fun x h => h.elim (fun f => ((marked x).mp f).1) (second x))
  refine ⟨insideA, fun x y e ay => ?_⟩
  by_cases h : bad y
  · exact .start (.inr ((parents x).mpr ⟨y,(marked y).mpr ⟨insideA y ay,h⟩,e⟩))
  · exact .left ay ⟨e,h,check y ay h⟩

/-- The gap counts chain keys strictly before the trigger. A trigger
in the chain occupies position gap+1. A trigger outside it has the
later gap slot. A moved key follows its lower witness in either case. -/
theorem stamp (lower gap : Nat) (onChain : Bool) :
    3*lower+1 < (if onChain then 3*(gap+1) else 3*gap+2) ↔
      lower ≤ gap := by
  cases onChain <;> simp <;> omega

/-- A nonchain key separated from a cut at insertion has a chain
witness on the required side. The witness persists under refinement. -/
theorem separated (actual gap : Nat) (miss : actual ≠ gap) :
    (actual ≤ gap → actual+1 ≤ gap) ∧
    (gap ≤ actual → gap+1 ≤ actual) := by omega

/-- A successful pair of tests puts the public lower witness past
every incoming cut and strictly before the group's own trigger. -/
theorem witnesses (lo hi incoming own : Nat)
    (ordered : lo ≤ hi) (late : incoming < lo) (early : hi ≤ own) :
    incoming < lo ∧ lo ≤ own := by omega

/-- Counts are measured in groups. The additive pass budget includes
all mask priors, insertion codes, choices and permanent triggers.
Local cuts and forced trigger errors are in z, scaled by M. -/
theorem accuracy (r : Nat → Nat) (k v budget z m M errors : Nat)
    (init : r 0 ≤ v)
    (step : ∀ i, i < k → 65536 * r (i+1) ≤ budget + 3*r i)
    (depth : 4096*v ≤ 2^k*m)
    (cost : budget ≤ 8*m)
    (reserve : 2048*z ≤ m)
    (loss : errors ≤ 2*M*(r k + z)) :
    512*errors ≤ M*m := by
  have h := Flood.passBound r k budget v init step
  have b := Nat.mul_le_mul_left (2^k) cost
  rw [Nat.mul_left_comm _ 8] at b
  have small : 2048*r k ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by exact Nat.pow_pos (by decide))
    rw [Nat.mul_left_comm _ 2048]
    rw [Nat.mul_left_comm _ 32768] at h
    omega
  have t := Nat.mul_le_mul_left M (show 1024*(r k + z) ≤ m by omega)
  rw [Nat.mul_left_comm] at t
  rw [Nat.mul_assoc 2 M] at loss
  omega

end LinearMatroid.GroupPortal
