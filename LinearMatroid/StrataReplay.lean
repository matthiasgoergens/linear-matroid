import LinearMatroid.PacketFlip
import LinearMatroid.PacketReplay

/-! Costs of forcing a hit, and growth along occupied strips. -/
namespace LinearMatroid.StrataReplay

/-- At fixed values of the other coins: the absent state has weight
u and the present state v. A bad event in either state forces a
witness in the present state. Includes the case u=0 of a forced hit. -/
theorem weighted {u v b₀ b₁ witness d : Nat}
    (odds : u + v ≤ d * v) (off : b₀ ≤ witness) (on : b₁ ≤ witness) :
    u*b₀ + v*b₁ ≤ d*(v*witness) := by
  calc
    _ ≤ u*witness + v*witness := Nat.add_le_add (Nat.mul_le_mul_left _ off)
      (Nat.mul_le_mul_left _ on)
    _ = (u+v)*witness := (Nat.add_mul ..).symm
    _ ≤ d*v*witness := Nat.mul_le_mul_right _ odds
    _ = _ := Nat.mul_assoc ..

/-- Two conditional halvings when the number of required cells
is halved. Quantities can be scaled by a common denominator. -/
theorem sample {m mid out cells : Nat}
    (start : m ≤ 8*cells) (one : 2*mid ≤ m + 2*cells)
    (two : 2*out ≤ mid + 2*cells) : out ≤ 4*cells := by omega

/-- The last occupied piece has size at most one plus four times all preceding
sizes. Those preceding positions must win except for prefix errors. -/
theorem occupied {prior last wins err : Nat} (geom : last ≤ 4*prior+1)
    (pref : prior ≤ wins + err) : prior + last ≤ 5*(wins+err)+1 := by omega

/-- At denominator d, the increase due to unpaired early positions
is proportional to the new count plus the prefix error. -/
theorem strip {d coarse fine err gaps bad : Nat}
    (shift : d*gaps ≤ 4*(5*(coarse+err)+1))
    (matched : coarse ≤ fine + err + gaps + bad) :
    d*coarse ≤ d*(fine+err+bad) + 20*(coarse+err) + 4 := by
  have h := Nat.mul_le_mul_left d matched
  rw [show fine + err + gaps + bad = fine + err + bad + gaps by omega,
    Nat.mul_add] at h
  omega

/-- A very small sum of relative losses over all stages is absorbed
at a stage attaining the largest count. -/
theorem absorb {peak start err cost : Nat}
    (atPeak : 4*peak ≤ 4*(start + cost) + peak + err) :
    peak ≤ 2*(start+cost+err) := by omega

/-- The final biased thinning may reuse a witness four times. -/
theorem last {coarse fine err bad : Nat} (matched : coarse ≤ 4*fine + bad + err)
    {start cost : Nat} (prev : fine ≤ 2*(start+cost+err)) :
    coarse ≤ 8*(start+cost) + 9*err + bad := by omega

end LinearMatroid.StrataReplay
