import Std

/-! Descending probes with a shared integer potential. A failed probe
deletes at least W/K weight. The only boost affects at most W/K.
The piecewise linear log avoids real arithmetic in the amortisation. -/
namespace LinearMatroid.RareProbe

def line (K w i : Nat) := K*i + (K*w) / 2^i
def potential (K w : Nat) := line K w w.log2

theorem down (K w i : Nat) (h : 2^(i+1) ≤ w) :
    line K w (i+1) ≤ line K w i := by
  have a : K*2 ≤ K*w / 2^i := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
    exact Nat.mul_le_mul_left K h
  unfold line
  rw [Nat.mul_succ K i,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  omega

theorem up (K w i : Nat) (h : w < 2^(i+1)) :
    line K w i ≤ line K w (i+1) := by
  have a : K*w / 2^i ≤ K*2 := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2^i), Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
    exact Nat.mul_le_mul_left K (by omega)
  unfold line
  rw [Nat.mul_succ K i,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  omega

theorem tangent (K w i : Nat) (pos : w ≠ 0) : potential K w ≤ line K w i := by
  unfold potential
  rcases Nat.le_total i w.log2 with h|h
  · generalize eq : w.log2 = k at h ⊢
    have a : 2^k ≤ w := eq ▸ Nat.log2_self_le pos
    clear eq
    induction k with
    | zero => simp [show i = 0 by omega]
    | succ k ih =>
      by_cases e : i = k+1
      · simp [e]
      exact Nat.le_trans (down K w k a)
        (ih (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a))
  induction i with
  | zero => simp [show w.log2 = 0 by omega]
  | succ i ih =>
    by_cases e : w.log2 = i+1
    · simp [e]
    exact Nat.le_trans (ih (by omega)) (up K w i
      (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))))

theorem visit (K B w z f : Nat) (p : w ≠ 0) (q : z ≠ 0)
    (step : K*z + f*w ≤ K*w + B*w) :
    potential K z + f ≤ potential K w + 2*B := by
  let u := 2^w.log2
  have lo : u ≤ w := Nat.log2_self_le p
  have hi : w ≤ 2*u := by
    have r : w < 2^(w.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.mul_comm] at r
    exact Nat.le_of_lt r
  have a := Nat.mul_le_mul_left f lo
  have b := Nat.mul_le_mul_left B hi
  rw [← Nat.mul_assoc,Nat.mul_comm B 2] at b
  have small : K*z/u + f ≤ K*w/u + 2*B := by
    have c := Nat.div_mul_le_self (K*z) u
    have d := Nat.lt_mul_div_succ (K*w) (show 0 < u from Nat.pow_pos (by decide))
    rw [Nat.mul_comm u,Nat.add_mul,Nat.one_mul] at d
    apply Classical.byContradiction
    intro h
    have e := Nat.mul_le_mul_right u (show K*w/u + 2*B + 1 ≤ K*z/u + f by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_mul] at e
    omega
  apply Nat.le_trans (Nat.add_le_add_right (tangent K z w.log2 q) f)
  unfold potential line
  unfold u at small
  omega

theorem update (K B w z f dropped gap : Nat)
    (del : f*w ≤ K*dropped) (tiny : K*gap ≤ w)
    (amount : z + dropped ≤ w + B*gap) :
    K*z + f*w ≤ K*w + B*w := by
  have h := Nat.mul_le_mul_left K amount
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm K B] at h
  have := Nat.mul_le_mul_left B tiny
  omega

/-- Total weight, visits, failed probes and final weight. -/
inductive Trace (K B : Nat) : Nat → Nat → Nat → Nat → Prop
  | nil {w} (pos : w ≠ 0) : Trace K B w 0 0 w
  | cons {w z f m g last} (pos : w ≠ 0) (next : z ≠ 0)
      (step : K*z + f*w ≤ K*w + B*w) (rest : Trace K B z m g last) :
      Trace K B w (m+1) (f+g) last

theorem amortised {K B w m f last : Nat} (tr : Trace K B w m f last) :
    potential K last + f ≤ potential K w + 2*B*m := by
  induction tr with
  | nil => simp
  | cons p q step _ ih =>
    have := visit _ _ _ _ _ p q step
    rw [Nat.mul_succ]
    omega

/-- With initial weight ≤ 2^h and a safe record boosted d times,
the same inequality pays for every failure and every loss. -/
theorem budget {K B w m f last h a d : Nat} (tr : Trace K B w m f last)
    (p : w ≠ 0) (menu : w ≤ 2^h) (record : (2^a)^d ≤ last) :
    K*(a*d) + f ≤ K*(h+1) + 2*B*m := by
  have u := tangent K w h p
  have small : K*w/2^h ≤ K := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2^h)]
    exact Nat.mul_le_mul_left K menu
  rw [← Nat.pow_mul] at record
  have low : a*d ≤ last.log2 := by
    apply Nat.le_of_not_gt
    intro bad
    have c := Nat.pow_le_pow_right (show 2 > 0 by decide) bad
    exact Nat.not_lt_of_ge (Nat.le_trans c record) Nat.lt_log2_self
  have a₁ := Nat.mul_le_mul_left K low
  have a₂ := amortised tr
  have lowPot : K*(a*d) ≤ potential K last := Nat.le_trans a₁ (Nat.le_add_right _ _)
  have upper : potential K w ≤ K*h + K := Nat.le_trans u (Nat.add_le_add_left small _)
  clear u small
  rw [Nat.mul_succ]
  omega

end LinearMatroid.RareProbe
