import LinearMatroid.Expiry
import LinearMatroid.PriorityRadius

namespace LinearMatroid.ChainTiers

/-- Between two consecutive sampled labels, at most one stride
of chain indices survives, counting the left anchor itself. -/
theorem gap (s first last : Nat) (pos : 0 < s) (ord : first ≤ last)
    (none : ∀ j, first < s*j → last < s*j) :
    last + 1 - first ≤ s := by
  apply Classical.byContradiction
  intro h
  obtain ⟨j,lo,hi⟩ := PriorityRadius.multiple first last s pos (by omega)
  have := none j lo
  omega

/-- Sandwiching the light labels leaves at most one extra label
per heavy label. rL is restriction rank, rH contracted-set rank. -/
theorem carry (r rL rH heavy : Nat)
    (mono : rL ≤ r) (size : rH ≤ heavy) :
    rL - (r - rH) ≤ heavy := by omega

/-- A stage solves twice on fresh labels and the old carry.
Save two units of the future budget for every still heavier label. -/
theorem stage (w fresh later old cost rest : Nat)
    (carryBound : old ≤ fresh + later)
    (paid : rest + 4*(2*w)*later ≤ cost) :
    2*w*(fresh + old) + rest + 4*w*(fresh+later) ≤
      8*w*fresh + cost := by
  have h := Nat.mul_le_mul_left (2*w) carryBound
  simp only [Nat.mul_add,Nat.mul_assoc] at h paid ⊢
  omega

/-- A whole sequence of stages, including empty ones. -/
def budget : Nat → List Nat → Nat
  | _, [] => 0
  | w, n::ns => 8*w*n + budget (2*w) ns

inductive Bill : Nat → Nat → List Nat → Nat → Prop
  | nil (w : Nat) : Bill w 0 [] 0
  | next {w old fresh new rest ns} (bound : new ≤ ns.sum)
      (tail : Bill (2*w) new ns rest) :
      Bill w old (fresh::ns) (2*w*(fresh+old)+rest)

theorem charge {w old ns cost} (run : Bill w old ns cost)
    (bound : old ≤ ns.sum) :
    cost + 4*w*ns.sum ≤ budget w ns := by
  induction run with
  | nil => simp [budget]
  | next b _ ih =>
    rw [List.sum_cons] at bound ⊢
    rw [budget]
    exact stage _ _ _ _ _ _ bound (ih b)

/-- Adding log mass increments along a shared population. Volume,
sample surprise, sorting information and boosts may all be scaled. -/
theorem telescope (old new v h gain cost u a pieces extra sorted : Nat)
    (inv : cost + 4096*gain + old ≤ h + 8*v + pieces)
    (one : sorted + 4096*u + new ≤ 8*a + extra + old) :
    cost + sorted + 4096*(gain+u) + new ≤ h + 8*(v+a) + pieces + extra := by
  omega

/-- Multiply expected counts by a common denominator. Parent mass
can overpay children in the final generation of a truncation. -/
theorem volume (n h v sort unres omitted err : Nat)
    (potential : sort + 4096*unres ≤ h + 9*v)
    (sparse : 1024*omitted ≤ v)
    (miss : err ≤ omitted + unres)
    (children : 48*v ≤ 48*n + 37*v + 912*err) :
    v ≤ 8*n + h ∧ sort ≤ 72*n + 10*h := by
  omega

/-- In a hidden chain, the nearest samples bound the number of
retained labels using a fixed gap. Indices start at zero. -/
theorem around (j i k r : Nat) (left : j ≤ i+r) (right : i ≤ j+r)
    (kdef : k = j-r) : k ≤ i ∧ i < k+(2*r+1) := by omega

end LinearMatroid.ChainTiers
