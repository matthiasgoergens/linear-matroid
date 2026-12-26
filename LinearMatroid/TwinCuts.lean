import Std

/-! See TWIN_CUTS.md. First separation of symmetric satellites.
All times are indices in the auxiliary list of cut coordinates. -/
namespace LinearMatroid.TwinCuts

def Fits (c : Nat → Nat) (i time d : Nat) : Prop :=
  (c time ≤ i + d ∧ i ≤ c time + d) ∧
  ∀ t, t < time → (c t + d ≤ i ∨ i + d ≤ c t)

/-- A hit at small radius rules out a later very large radius
at any nearby centre. -/
theorem separate {c : Nat → Nat} {i j a b d D w : Nat}
    (l : Fits c i a d) (r : Fits c j b D)
    (close : i < j+w ∧ j < i+w) (gap : w+d ≤ D) : b ≤ a := by
  apply Nat.le_of_not_lt; intro h
  have old := r.2 a (by omega)
  have near := l.1
  omega

def Double (c : Nat → Nat) (t : Nat → Nat) (d w i : Nat) : Prop :=
  Fits c i (t i) d ∧ ∃ D, w+d ≤ D ∧ Fits c i (t i) D

/-- Centres in one bucket with the same small candidate and a
well-separated larger candidate must have the same stopping cut. -/
theorem sameCut {c t : Nat → Nat} {i j d w : Nat}
    (a : Double c t d w i) (b : Double c t d w j)
    (close : i < j+w ∧ j < i+w) : t i = t j := by
  obtain ⟨si,_,gi,li⟩ := a
  obtain ⟨sj,_,gj,lj⟩ := b
  exact Nat.le_antisymm (separate sj li ⟨close.2,close.1⟩ gi)
    (separate si lj close gj)

theorem bucket (c t : Nat → Nat) (d w base : Nat) (xs : List Nat)
    (nd : xs.Nodup)
    (ok : ∀ i ∈ xs, base ≤ i ∧ i < base+w ∧ Double c t d w i) :
    xs.length ≤ 2*d+1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have h := ok x (by simp)
    let low := c (t x) - d
    have sub : (x::xs) ⊆ List.range' low (2*d+1) := by
      intro i hi
      have a := ok i hi
      have eq := sameCut a.2.2 h.2.2 (by omega)
      have ne := a.2.2.1.1
      rw [eq] at ne
      rw [List.mem_range']; refine ⟨i-low, ?_⟩; simp only [Nat.one_mul]
      unfold low
      omega
    simpa using nd.length_le_of_subset sub

/-- A surviving local part of a binary dependence or codeword
still has at least g minus the removed positions. -/
theorem residual (g removed weight localWeight : Nat)
    (distance : g ≤ weight) (puncture : weight ≤ localWeight + removed)
    (light : 2*removed < g) : g < 2*localWeight := by omega

/-- For each group count the labels processed before its first
separation or before t individual removals, whichever happens first.
There are 192t labels in a group. -/
theorem bill (t progress hits cold incidences : Nat)
    (cost : t*cold ≤ incidences)
    (count : progress ≤ 192*t*hits + 192*cold) :
    t*progress ≤ 192*(t*t*hits + incidences) := by
  have h := Nat.mul_le_mul_left t count
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm t 192,
      Nat.mul_assoc 192 t t, Nat.mul_assoc 192 (t*t),
      ← Nat.mul_assoc t 192 cold, Nat.mul_comm t 192,Nat.mul_assoc 192 t cold] at h
  omega

end LinearMatroid.TwinCuts
