import LinearMatroid.TrimReplay

/-! Use the same posterior for a matched product sample and a second
product sample that moves intermediate rates to a common floor. -/
namespace LinearMatroid.BandEdit
open MaskBoundary

abbrev d : Rat := 29062/100000
abbrev b : Rat := 18432/10000
abbrev c : Rat := 1242/1000
abbrev t : Rat := 116/100
abbrev a : Rat := 39/100
abbrev w : Rat := 14/100

def save (p q : Rat) : Rat :=
  if p ≤ a then p-a else if q ≤ a then (p-a)*(1-q/a) else 0

def up (p : Rat) := if p ≤ a then a else p
def edit (p q : Rat) := if q ≤ a then a else up p

/-- u is survival at raised rates, v after thinning. The rank
difference on the right is nonpositive only after summation. -/
theorem transfer (p q u v : Rat) (lo : u ≤ q) (more : u ≤ v) :
    edit p q + v + save p q ≤
      p + q + (edit p q*v - up p*u)/a := by
  have := Rat.mul_nonneg (show 0 ≤ up p-a by unfold up; split <;> grind)
    (show 0 ≤ v-u by grind)
  have := Rat.mul_nonneg (show 0 ≤ up p-a by unfold up; split <;> grind)
    (show 0 ≤ q-u by grind)
  unfold edit save up a at *
  split <;> split <;> grind

theorem lipschitz (p r q : Rat) (lo : 0 ≤ q) (pr : p ≤ r) :
    save p q ≤ save r q ∧ save r q ≤ save p q + (r-p) := by
  have := Rat.mul_nonneg (show 0 ≤ r-p by grind) lo
  unfold save a
  by_cases h : q ≤ 39/100
  · have := Rat.mul_nonneg (show 0 ≤ r-p by grind) (show 0 ≤ 39/100-q by grind)
    by_cases l : r ≤ 39/100
    · grind
    have := Rat.mul_nonneg (show 0 ≤ r-39/100 by grind) (show 0 ≤ 39/100-q by grind)
    have := Rat.mul_nonneg (show 0 ≤ r-39/100 by grind) lo
    grind
  grind

/-- Cost relative to the stable case z=q, e=q. -/
theorem penalty (q z e : Rat) (zl : 0 ≤ z) (zh : z ≤ 1/2) (zq : z ≤ q)
    (ch : z*(1-q) ≤ (1-z)*e) :
    let loss := c*t*q*(q-e)-(1-w)*(q-z)
    (q ≤ 373/1000 → loss ≤ 0) ∧
    loss ≤ 31/10*(q-373/1000)*(q-373/1000) := by
  intro loss
  have h := Rat.mul_le_mul_of_nonneg_left ch (show 0 ≤ q by grind)
  have nz := Rat.mul_nonneg (show 0 ≤ q-z by grind) (show 0 ≤ 1-z by grind)
  have s := sq (230072/100000*(q-373/1000)-172/100*(q-z))
  have sqn := sq (q-z)
  have ss := sq (q-373/1000)
  have bound : (1-z)*loss ≤ (230072/100000*q-86/100-86/100*(q-z))*(q-z) := by
    unfold loss c t w
    grind
  constructor
  · intro l
    have := Rat.mul_nonneg (show 0 ≤ 373/1000-q by grind) (show 0 ≤ q-z by grind)
    by_cases bad : 0 < loss
    · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
      grind
    grind
  · apply Classical.byContradiction
    intro hn
    have bad : 31/10*(q-373/1000)*(q-373/1000) < loss := by grind
    have := Rat.mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-z by grind) ss
    have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    grind

theorem margin (q z g p : Rat) (zl : 0 ≤ z) (zq : z ≤ q) (_qh : q ≤ 1)
    (rate : (p = t*q ∧ p ≤ 1) ∨ (p = 1 ∧ 1 ≤ t*q))
    (post : (1/2 ≤ z ∧ 1-q-d ≤ g ∧ q-1 ≤ g) ∨
            (z ≤ 1/2 ∧ z*(1-q) ≤ (1-z)*(g+d) ∧ 0 ≤ g+d)) :
    1-z-p+b*(p*q-d)+c*p*g+w*(save p q+z-q) ≥ 9/100000 := by
  have pl : 0 ≤ p := by unfold t at *; grind
  have nn (hp : a ≤ p) : 0 ≤ save p q := by
    by_cases h : q ≤ a
    · have := Rat.mul_nonneg (show 0 ≤ p-a by grind) (show 0 ≤ a-q by grind)
      unfold save a at *
      grind
    unfold save
    grind
  rcases post with ⟨hz,hi,lo⟩|⟨zh,ch,el⟩
  · have := Rat.mul_le_mul_of_nonneg_left hi pl
    have := nn (by unfold a t at *; grind)
    unfold b c t d w at *
    rcases rate with ⟨eq,_⟩|⟨eq,_⟩
    · subst p
      have := sq (q-815884/1000000)
      grind
    · subst p
      grind
  have h := penalty q z (g+d) zl zh zq ch
  unfold b c t d w at *
  rcases rate with ⟨eq,ph⟩|⟨eq,_⟩
  · subst p
    by_cases l : q ≤ 373/1000
    · have := h.1 l
      unfold save a
      by_cases r : 116/100*q ≤ 39/100
      · have := sq (q-33758/100000)
        grind
      have := sq (q-359899/1000000)
      grind
    have := nn (by unfold a; grind)
    have := sq (q-373/1000)
    grind
  · subst p
    have := nn (by unfold a; grind)
    grind

theorem surplus (gain k eta zeta : Rat)
    (h : 9/100000 ≤ gain+b*(k-d)+5*zeta+6*eta)
    (e : eta ≤ 1/1000000) (z : zeta ≤ 1/1000000) :
    b*(d-k)+1/16000 < gain := by grind

end LinearMatroid.BandEdit
