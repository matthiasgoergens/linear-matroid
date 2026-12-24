import LinearMatroid.TableRounds

/-! Sampled row anchors in the union of first differences.
Column numbers are their hidden ranks, used only for analysis. -/
namespace LinearMatroid.TableSample
open TableRounds
variable {α β : Type} {v : α → Nat → β}
variable {x y a b : α} {i j k : Nat}

theorem swap (h : first v x y i) : first v y x i :=
  ⟨Ne.symm h.1,fun p l => (h.2 p l).symm⟩

/-- At the known first difference k of two anchors, choosing an
anchor matching x there wins the tournament. An unmatched third
symbol gives a tie. -/
theorem choose (ab : first v a b k) (xa : first v x a i) (xb : first v x b j)
    (rule : v x k = v b k → v x k = v a k) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  have eq : i = k := by
    rcases Nat.lt_trichotomy i k with h|h|h
    · exact False.elim (xa.1 ((xb.2 i lt).trans (ab.2 i h).symm))
    · exact h
    · exact False.elim (ab.1 ((xa.2 k h).symm.trans (xb.2 k (by omega))))
  subst k
  exact xa.1 (rule (xb.2 i lt))

def agrees (v : α → Nat → β) (x y : α) (k : Nat) :=
  ∀ p, p ≤ k → v x p = v y p

/-- For two rows with the same departure column only the earlier
anchor differences and the departure symbols matter. -/
theorem bucket (xa : first v x a i) (yb : first v y b i) :
    agrees v x y i ↔ v x i = v y i ∧ ∀ p, p < i → v a p = v b p := by
  constructor
  · intro h
    exact ⟨h i (by omega),fun p l =>
      (xa.2 p l).symm.trans ((h p (by omega)).trans (yb.2 p l))⟩
  rintro ⟨h,e⟩ p l
  by_cases eq : p = i
  · exact eq ▸ h
  have m : p < i := by omega
  exact (xa.2 p m).trans ((e p m).trans (yb.2 p m).symm)

/-- A child is sample-free. Each sample row differs from its
members by the departure index, since the anchor maximises it. -/
theorem emptyChild (xs : first v x b j) (best : j ≤ i) :
    ¬ agrees v x b i := fun h => xs.1 (h j best)

/-- Any unreported first difference must be internal to a child.
If both departures are later, the anchors themselves report it. -/
theorem residual (xy : first v x y k) (xa : first v x a i) (yb : first v y b j)
    (bestX : ∀ u, first v x b u → u ≤ i)
    (bestY : ∀ u, first v y a u → u ≤ j)
    (newX : k ≠ i) (newY : k ≠ j) (newAB : ¬ first v a b k) :
    i = j ∧ agrees v x y i := by
  have small : i < k ∨ j < k := by
    apply Classical.byContradiction
    intro no
    have l : k < i := by omega
    have r : k < j := by omega
    apply newAB
    constructor
    · intro e
      exact xy.1 ((xa.2 k l).trans (e.trans (yb.2 k r).symm))
    intro p h
    exact (xa.2 p (by omega)).symm.trans ((xy.2 p h).trans (yb.2 p (by omega)))
  have one (h : i < k) : i ≤ j := by
    apply bestY i
    exact ⟨fun e => xa.1 ((xy.2 i h).trans e),
      fun p l => (xy.2 p (by omega)).symm.trans (xa.2 p l)⟩
  have two (h : j < k) : j ≤ i := by
    apply bestX j
    exact ⟨fun e => yb.1 ((xy.2 j h).symm.trans e),
      fun p l => (xy.2 p (by omega)).trans (yb.2 p l)⟩
  have li : i < k := by
    apply Classical.byContradiction
    intro no
    have h := bestY k ⟨fun e => xy.1 ((xa.2 k (by omega)).trans e.symm),
      fun p l => (xy.2 p l).symm.trans (xa.2 p (by omega))⟩
    omega
  have lj : j < k := by
    apply Classical.byContradiction
    intro no
    have h := bestX k ⟨fun e => xy.1 (e.trans (yb.2 k (by omega)).symm),
      fun p l => (xy.2 p l).trans (yb.2 p (by omega))⟩
    omega
  exact ⟨Nat.le_antisymm (one li) (two lj),fun p l => xy.2 p (by omega)⟩

/-- A pair with one sampled endpoint is fully accounted for. -/
theorem sampled (xy : first v x y k) (xa : first v x a i) (best : k ≤ i)
    (miss : k ≠ i) : first v a y k := by
  exact ⟨fun e => xy.1 ((xa.2 k (by omega)).trans e),
    fun p h => (xa.2 p (by omega)).symm.trans (xy.2 p h)⟩

/-- If the sampled minimum of every pair touched by a column is
earlier, that column cannot be a true minimum of any such pair. -/
theorem filter (xy : first v x y k) (different : v x i ≠ v y i) : k ≤ i :=
  Nat.le_of_not_gt (fun h => different (xy.2 i h))

end LinearMatroid.TableSample
