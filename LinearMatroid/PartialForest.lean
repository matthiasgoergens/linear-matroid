import Std

/-! Integer accounting for incomparable partial matchings.
Lengths are integer prices, with all k forest grids using the same shift. -/
namespace LinearMatroid.PartialForest

/-- A period of grid shifts picks every price unit once. If the
total bill is below q periods, some shift loses fewer than q. -/
theorem cheap (bills : List Nat) (q : Nat)
    (h : bills.sum < bills.length * q) :
    ∃ b ∈ bills, b < q := by
  induction bills with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x < q
    · exact ⟨x,by simp,e⟩
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at h
    obtain ⟨b,hb,lt⟩ := ih (by omega)
    exact ⟨b,by simp [hb],lt⟩

/-- Each original endpoint that survives in its own new basis is either
a new common winner or an endpoint of the new matching. New common
winners on X use one new Y slot each. Count only edges from X to Y. -/
theorem recover (d m lostX lostY commonX edges wrongY bill : Nat)
    (source : d ≤ lostX + commonX + edges)
    (target : commonX + wrongY ≤ lostY)
    (cost : lostX + lostY ≤ bill)
    (cheapShift : bill < d - m + 1) (size : m ≤ d) :
    m ≤ edges - wrongY := by omega

/-- A segment avoiding all multiples of w with a fixed phase
lies within a single grid cell. -/
theorem segment (a b shift w : Nat) (hw : 0 < w)
    (same : (a+shift)/w = (b+shift)/w) : b ≤ a + (w-1) := by
  have e := Nat.div_add_mod (a+shift) w
  have f := Nat.div_add_mod (b+shift) w
  have g := Nat.mod_lt (b+shift) hw
  rw [same] at e
  omega

/-- Optimal integer spacing w = floor(S/q)+1. The two disjoint
branches of a path cost at most 2(w-1) per forest per edge. -/
theorem spacing (S q k m cost : Nat) (hq : 0 < q)
    (bound : cost ≤ 2*k*m*(S/q)) :
    S < (S/q+1)*q ∧ cost*q ≤ 2*k*m*S := by
  constructor
  · have e := Nat.div_add_mod S q
    have g := Nat.mod_lt S hq
    rw [Nat.succ_mul,Nat.mul_comm (S/q)]
    omega
  · apply Nat.le_trans (Nat.mul_le_mul_right q bound)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self S q)
end LinearMatroid.PartialForest
