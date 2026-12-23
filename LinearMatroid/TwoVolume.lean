import Std

/-! Accounting for two-sided packets in the orientation with at least
half the labels rejected. Dummy auxiliary labels and repair sentinels
pay twice, for enlarging the sample and absorbing possible rejections. -/
namespace LinearMatroid.TwoVolume

structure Pass (n d h m u repairs s r z : Nat) : Prop where
  majority : n ≤ 2*d
  packets : 16*m ≤ n
  tail : n ≤ 16*m + 15*h
  auxiliaries : 48*u ≤ n + 96*h
  sentinels : repairs ≤ 2*h
  sample : s = m + u + repairs
  pop : d ≤ 12*r + 11*h
  cover : r ≤ z + u + repairs

/-- The rounding loss is at most 11/12 per batch. Each auxiliary or
repair costs one sample label and can displace five marked labels. -/
theorem gain {n d h m u repairs s r z : Nat}
    (p : Pass n d h m u repairs s r z) :
    n + 48*s ≤ 48*(5*z) + 1372*h := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := p
  omega

theorem progress {n d h m u repairs s r z : Nat}
    (p : Pass n d h m u repairs s r z) (few : 8192*h ≤ n) :
    n + 96*s ≤ 96*(5*z) := by
  have := gain p
  omega

/-- A residual containing at most n minus the five labels per main hit
gives a strict size decrease in both children and a joint shrink bound. -/
theorem shrink {n d h m u repairs s r z t : Nat}
    (p : Pass n d h m u repairs s r z) (few : 8192*h ≤ n)
    (nonempty : 0 < n) (residual : t + 5*z ≤ n) :
    s < n ∧ t < n ∧ 96*(s+t) ≤ 95*n := by
  have := progress p few
  omega

/-- If the local comparison charge is at most C per original label,
the inductive comparison budget is 96C per label. -/
theorem recurrence {n s t C localCost sampleCost residualCost : Nat}
    (small : 96*(s+t) ≤ 95*n) (here : localCost ≤ C*n)
    (child₁ : sampleCost ≤ (96*C)*s) (child₂ : residualCost ≤ (96*C)*t) :
    localCost + sampleCost + residualCost ≤ (96*C)*n := by
  have e := Nat.mul_le_mul_left C small
  rw [Nat.mul_left_comm C 96, Nat.mul_add C, Nat.mul_left_comm C 95] at e
  simp only [Nat.mul_assoc] at child₁ child₂ ⊢
  omega

theorem linear {n d h m u repairs s r z t C localCost sampleCost residualCost : Nat}
    (p : Pass n d h m u repairs s r z) (few : 8192*h ≤ n)
    (nonempty : 0 < n) (residual : t + 5*z ≤ n)
    (here : localCost ≤ C*n)
    (child₁ : sampleCost ≤ (96*C)*s) (child₂ : residualCost ≤ (96*C)*t) :
    s < n ∧ t < n ∧ localCost + sampleCost + residualCost ≤ (96*C)*n := by
  obtain ⟨u,v,w⟩ := shrink p few nonempty residual
  exact ⟨u,v,recurrence w here child₁ child₂⟩

end LinearMatroid.TwoVolume
