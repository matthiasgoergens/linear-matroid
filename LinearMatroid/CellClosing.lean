import LinearMatroid.SealForest
import LinearMatroid.StarGaps

namespace LinearMatroid.CellClosing

def stamp (cut : Nat → Nat) (j : Nat) (fresh : Bool) :=
  if fresh then cut (j+1) else cut j

/-- Outside the closed block the target arrived strictly later.
Inside the block a crossing between pieces goes from old to fresh. -/
theorem separate {cut : Nat → Nat} {x y i j t : Nat} {fresh : Bool}
    (mono : ∀ u v, u ≤ v → cut u ≤ cut v)
    (first : x ≤ cut (i+1)) (last : cut t < y)
    (present : i ≤ j) (newest : fresh = true ↔ i = j)
    (cross : j < t ∨ (i < j ∧ t = j)) :
    x ≤ stamp cut j fresh ∧ stamp cut j fresh < y := by
  cases fresh with
  | true =>
    have eq := newest.mp rfl
    have := mono (j+1) t (by omega)
    subst i
    simp [stamp]
    omega
  | false =>
    have ne : i ≠ j := fun e => Bool.noConfusion (newest.mpr e)
    have := mono (i+1) j (by omega)
    have := mono j t (by omega)
    simp [stamp]
    omega

/-- A terminal block uses a fictitious closing cell after all arrivals. -/
theorem alternatives {i t j : Nat} {sameBlock samePiece : Prop}
    (forward : i ≤ t) (together : t ≤ j → sameBlock)
    (joined : sameBlock → (i = j ↔ t = j) → samePiece)
    (apart : ¬samePiece) :
    j < t ∨ (i < j ∧ t = j) := by
  by_cases late : j < t
  · exact .inl late
  have eq := together (by omega)
  have diff : ¬ (i = j ↔ t = j) := fun e => apart (joined eq e)
  omega

variable {α : Type}

/-- Only source stamps and the crossing neighbourhood are needed. -/
theorem proposal (rank price : α → Nat) (x y : α) (rows : List α)
    (mem : x ∈ rows) (ok : ∀ z ∈ rows, rank z ≤ price z ∧ price z < rank y) :
    rank x ≤ price x ∧ price x ≤ (rows.map price).foldr max 0 ∧
      (rows.map price).foldr max 0 < rank y :=
  Seal.prices rank price x y rows mem (ok x mem).1 (fun z h => (ok z h).2)

/-- At most n date bits regardless of how many fresh vertices arrive. -/
theorem dates (sizes : List Nat) (a n : Nat) (large : ∀ m ∈ sizes, a < m)
    (volume : sizes.sum ≤ n) : sizes.length * a ≤ n := by
  suffices sizes.length * a ≤ sizes.sum by omega
  clear volume
  induction sizes with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp large
    specialize ih t
    rw [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Use the larger public nomination in the two polarities. -/
theorem score (hit hw hl q qw ql bad e : Nat)
    (covered : hit ≤ hw + hl) (wins : hw ≤ qw + bad) (losses : hl ≤ ql + bad)
    (choose : qw ≤ q ∧ ql ≤ q) (restore : e ≤ bad) :
    hit + 24*e ≤ 2*q + 26*bad := by omega

/-- Expected values, with comparison bills divided by the record rate.
The two experiments can be charged separately even if reports overlap. -/
theorem deficit (mass rows small lost best reports bill prep errors : Rat)
    (witness : mass ≤ 1735 * rows - 10000 * small)
    (choice : 1735 * (rows - lost) - 10000 * (small + best) ≤
      1735 * reports - 10000 * bill)
    (record : 1735 * reports ≤ 10000 * (prep + bill) + 20010 * errors)
    (restore : errors ≤ lost) :
    mass ≤ 10000 * (prep + best) + 21745 * lost := by grind

/-- A slice cheap per label has positive deficit on its larger shore. -/
theorem cheap (size shore cost : Rat) (pos : 0 ≤ size) (majority : size ≤ 2 * shore)
    (low : 25 * cost ≤ size) :
    467 * size ≤ 1735 * shore - 10000 * cost := by grind

end LinearMatroid.CellClosing
