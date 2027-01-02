import LinearMatroid.DeepVictims
import LinearMatroid.BatchSpill

/-! Decision replay with the most confident bits provisionally forced. -/
namespace LinearMatroid.TrimReplay
open MaskBoundary

abbrev d : Rat := 581/2000
abbrev b : Rat := 1844/1000
abbrev c : Rat := 1248/1000
abbrev t : Rat := 116/100

/-- Apply this to a posterior bit error, before averaging over masks. -/
def price (e : Rat) := max (e-d) (-e)

theorem charge (e : Rat) :
    price e = if 2*e ≤ d then -e else e-d := by
  unfold price
  split <;> grind

theorem major (e : Rat) :
    e-d ≤ price e ∧ -e ≤ price e := by unfold price; grind

private theorem floorBound (z q e p u s : Rat)
    (zl : 0 ≤ z) (zh : z ≤ 1/2) (pl : 0 ≤ p)
    (ch : z*(1-q) ≤ (1-z)*e)
    (low : u ≤ 1248/1000*p*(1-q)) (sqroot : s*s ≤ u) :
    2*s-u ≤ 1-z+1248/1000*p*e := by
  have := Rat.mul_le_mul_of_nonneg_left ch pl
  have := Rat.mul_le_mul_of_nonneg_left low zl
  have := sq (1-z-s)
  apply Classical.byContradiction
  intro h
  have bad : 1-z+1248/1000*p*e < 2*s-u := by grind
  have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
  grind


/-- g is the mean replay price, with posterior floor errors charged
separately. On the high side both lower bounds are available. -/
theorem margin (q z g p : Rat) (zl : 0 ≤ z) (zq : z ≤ q) (_qh : q ≤ 1)
    (rate : (p = t*q ∧ p ≤ 1) ∨ (p = 1 ∧ 1 ≤ t*q))
    (post : (1/2 ≤ z ∧ 1-q-d ≤ g ∧ q-1 ≤ g) ∨
            (z ≤ 1/2 ∧ z*(1-q) ≤ (1-z)*(g+d) ∧ 0 ≤ g+d)) :
    1-z-p+b*(p*q-d)+c*p*g ≥ 15/100000 := by
  unfold b c t d at *
  have pl : 0 ≤ p := by grind
  rcases post with ⟨_,hi,lo⟩|⟨zh,ch,el⟩
  · have := Rat.mul_le_mul_of_nonneg_left hi pl
    rcases rate with ⟨eq,_⟩|⟨eq,_⟩
    · subst p
      have := sq (q-81931/100000)
      grind
    · subst p
      grind
  let e := g+581/2000
  have pay := Rat.mul_nonneg pl el
  have fb := floorBound z q e p
  rcases rate with ⟨eq,ph⟩|⟨eq,_⟩
  · subst p
    have := sq (q-408/1000)
    by_cases l : q ≤ 408/1000
    · have aux : 144768/100000*q*(q-e) ≤ q-z := by
        have := Rat.mul_le_mul_of_nonneg_left ch (show 0 ≤ q by grind)
        have := Rat.mul_nonneg (show 0 ≤ 1-z-144768/100000*q by grind) (show 0 ≤ q-z by grind)
        apply Classical.byContradiction
        intro h
        have bad : q-z < 144768/100000*q*(q-e) := by grind
        have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
        unfold e at *
        grind
      have := sq (q-359737/1000000)
      unfold e at *
      grind
    by_cases m : q ≤ 55/100
    · have := Rat.mul_nonneg (show 0 ≤ q-408/1000 by grind) (show 0 ≤ 55/100-q by grind)
      have := fb (349/1000) (59/100) zl zh pl ch (by grind) (by grind)
      unfold e at *
      grind
    have := sq (q-55/100)
    by_cases n : q ≤ 7/10
    · have := Rat.mul_nonneg (show 0 ≤ q-55/100 by grind) (show 0 ≤ 7/10-q by grind)
      have := fb (30/100) (54/100) zl zh pl ch (by grind) (by grind)
      unfold e at *
      grind
    have := sq (q-7/10)
    by_cases o : q ≤ 8/10
    · have := Rat.mul_nonneg (show 0 ≤ q-7/10 by grind) (show 0 ≤ 8/10-q by grind)
      have := fb (23/100) (47/100) zl zh pl ch (by grind) (by grind)
      unfold e at *
      grind
    have := sq (q-8/10)
    grind
  · subst p
    grind


open Classical LocalOrder Freeze Nomination Noisy SharedPadding BatchSpill
noncomputable section
variable {α : Type}

/-- A predictor on the free part is scored only on that part.
In particular there is no second charge for forcing a wrong label. -/
theorem freeErrors (M : Rank α) (C D R : Mask α) (apart : ∀ x, C x → ¬D x)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => allowed C D x ∧ ¬(R x ↔ truth M x t)) xs ≤
      dist R (rest M C D) xs + wrong M C D xs := by
  have bill := exactBill M C D apart xs full
  have u := total M (outside D) allItems xs
  rw [show pool (outside D) allItems xs = allItems by
    funext x; simp [pool,seen,allItems,full]] at u
  have v := greedy_rank M C xs
  rw [show seen C xs = C by funext x; simp [seen,full]] at v
  have cnt (ys : List α) :
      tally (takeItem M C) ys ≤ sizeOfMask C ys ∧
      tally (fun x t => allowed C D x ∧ ¬(R x ↔ truth M x t)) ys ≤
        dist R (rest M C D) ys + spill M C D ys := by
    induction ys with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons x t ih =>
      have inc (p : takeItem M C x t) : C x := p.1
      simp only [dist,spill,sizeOfMask,tally] at ih ⊢
      grind
  have := cnt xs
  omega
end

theorem replay (active forced err movement size slack : Rat)
    (bayes : active ≤ err+movement)
    (minor : err ≤ d*size+forced+slack) :
    active-d*size-forced ≤ movement+slack := by grind

theorem surplus (gain k eta zeta : Rat)
    (h : 15/100000 ≤ gain+b*(k-d)+5*zeta+6*eta)
    (e : eta ≤ 1/1000000) (z : zeta ≤ 1/1000000) :
    b*(d-k)+1/8000 < gain := by grind

theorem squeeze (a x y l h u v : Rat)
    (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1-a)
    (uv : v ≤ u) (u1 : u ≤ 1)
    (lower : l = a+116/100*v ∨ l = 1-a)
    (upper : h ≤ a+116/100*u) (lo : x ≤ l) (hi : h ≤ y) :
    a*(y-x) ≤ 116/100*(x*u-y*v) + 2*((l-x)+(y-h)) := by
  rcases lower with h'|h'
  · have := Rat.mul_le_mul_of_nonneg_left upper x0
    have := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind)
      (show 0 ≤ l-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show x ≤ 1 by grind)
      (show 0 ≤ y-h by grind)
    subst l
    grind
  · have := Rat.mul_le_mul_of_nonneg_left uv x0
    have := Rat.mul_le_mul_of_nonneg_left (show v ≤ 1 by grind)
      (show 0 ≤ y-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right a1 (show 0 ≤ y-x by grind)
    grind

end LinearMatroid.TrimReplay

namespace LinearMatroid.TrimReplay
open MaskBoundary

abbrev high : Rat := 82/100
abbrev limit : Rat := 2906/10000
def low (s : Rat) := 48/100-102/1000*s

theorem weights (s : Rat) (l : 412/1000 ≤ s) (u : s ≤ 5/2) :
    0 < 1-low s-s*low s ∧ s*low s < high ∧ 1-high < s*low s := by
  have := sq (s-19/10)
  have := sq (s-235/100)
  have := Rat.mul_nonneg (show 0 ≤ s-412/1000 by grind) (show 0 ≤ 5/2-s by grind)
  unfold low high
  grind

/-- Two-point mixture obstruction before the high rate caps.
Cancel h-l from the first test and the slope from the second. -/
theorem before (s : Rat) (_l : 412/1000 ≤ s) (u : s*high ≤ 1) :
    s*(low s+high-(1+s)*low s*high) < limit*(1+s) ∧
    0 < (high*s+high-1)*low s*(limit-low s) +
      (1-low s-s*low s)*high*(limit-1+high) := by
  unfold low high limit at *
  have ub : 0 ≤ 122/100-s := by grind
  have := Rat.mul_nonneg ub (sq (s-115/100))
  have := Rat.mul_nonneg ub (sq (s-1158/1000))
  have := sq (s-11505/10000)
  have := sq (s-11581/10000)
  have := sq (s-115/100)
  have := sq (s-1158/1000)
  grind

theorem afterCap (s : Rat) (l : 1 ≤ s*high) (u : s ≤ 5/2) :
    0 < high*(limit-s*low s*low s)+(1-low s-s*low s)*(limit-high) ∧
    0 < high*s*low s*(limit-low s)+(1-low s-s*low s)*(limit-1+high) := by
  unfold low high limit at *
  have lb : 0 ≤ s-1219/1000 := by grind
  have ub : 0 ≤ 5/2-s := by grind
  have := Rat.mul_nonneg ub (sq (s-1219/1000))
  have := Rat.mul_nonneg ub lb
  have := sq (s-1219/1000)
  grind

end LinearMatroid.TrimReplay
