import LinearMatroid.BlockSandwich

/-! Charging local uncertainty only to outsiders. -/
namespace LinearMatroid.BlockCredit
open BlockSandwich

/-- The ID-ordered scans agree except on at most u block labels.
Only bases between these scans need records. -/
theorem misses {d u m bad : Nat}
    (tr : Pass (3*d) m 1 u bad) (menu : m ≤ 2^(2*u)) :
    d*bad ≤ u := by
  have h : 3*d*bad ≤ u+2*u := by
    apply HiddenChain.ticket
    have g := growth tr
    rw [Nat.mul_one] at g
    exact Nat.le_trans g (Nat.mul_le_mul_left _ menu)
  rw [Nat.mul_assoc] at h
  omega

/-- A pin in an omitted slot cannot witness a loss in a retained
slot. Treat it as if its lower endpoint had increased by one. -/
theorem pin {l h i : Nat} (early : l ≤ i) (distinct : l = h → l ≠ i) :
    (if l = h then l+1 else l) ≤ i := by split <;> omega

/-- D is the initial depth scale, u the initial outsider count, a
the cumulative number of arrivals in blocks retained at their arrival.
The reserve grows while depth d shrinks. -/
def reserve (D u a d : Nat) := 4*D*u ≤ d*(D*a + 4*u)

theorem start (D u : Nat) : reserve D u 0 D := by
  simp only [reserve,Nat.mul_zero,Nat.zero_add]
  rw [Nat.mul_comm 4 D,Nat.mul_assoc]
  exact Nat.le_refl _

theorem advance {D u a d f e : Nat} (inv : reserve D u a d)
    (many : 3*u < d*f) (next : 2*d ≤ 3*e) :
    reserve D u (a+f) e := by
  unfold reserve at *
  have h := Nat.mul_le_mul_left D (Nat.le_of_lt many)
  rw [← Nat.mul_assoc D 3,Nat.mul_comm D 3,← Nat.mul_assoc D d,Nat.mul_comm D d,
    Nat.mul_assoc d] at h
  have le := Nat.mul_le_mul_right (D*(a+f)+4*u) next
  rw [Nat.mul_add D a f,show D*a+D*f+4*u = D*a+4*u+D*f by omega,
    Nat.mul_assoc 2,Nat.mul_assoc 3,Nat.mul_add d] at le
  rw [Nat.mul_add D a f,show D*a+D*f+4*u = D*a+4*u+D*f by omega]
  rw [Nat.mul_assoc 4 D] at inv ⊢
  rw [Nat.mul_assoc 3 D] at h
  omega

theorem finish {D u a d f bad gap skipped left : Nat}
    (inv : reserve D u a d) (pos : 0 < d)
    (few : d*f ≤ 3*u) (err : d*bad ≤ u) (width : gap ≤ f+bad)
    (discard : D*skipped ≤ u) (size : left + a ≤ u + gap + skipped) :
    D*left ≤ D*u + 5*u := by
  have g := Nat.mul_le_mul_left d width
  rw [Nat.mul_add] at g
  have h := Nat.mul_le_mul_left D (show d*gap ≤ 4*u by omega)
  rw [← Nat.mul_assoc D d,Nat.mul_comm D d,Nat.mul_assoc d,← Nat.mul_assoc D 4,Nat.mul_comm D 4] at h
  unfold reserve at inv
  have z := Nat.le_of_mul_le_mul_left (Nat.le_trans h inv) pos
  have := Nat.mul_le_mul_left D size
  simp only [Nat.mul_add] at this
  omega

/-- Each pass spends at most 6*d comparisons per original outsider. -/
theorem budget {d f u : Nat} (many : 3*u < d*f) (cap : f ≤ u) :
    (2*d+2)/3 < d ∧ 6*d + 36*((2*d+2)/3) ≤ 36*d := by
  have : 3 < d := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul (show d ≤ 3 by omega) cap
    omega
  omega

end LinearMatroid.BlockCredit
