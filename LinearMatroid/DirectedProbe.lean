import Std

/-! Quantile searches when surviving records predict the sign of each test. -/
namespace LinearMatroid.DirectedProbe

private theorem upper (a b n : Nat) :
    a*(a+b)^n ≤ a^(n+1) + n*b*(a+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (a+b) ih
    have g := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_add_right a b) (n+1))
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc (n*b),← Nat.pow_succ, Nat.mul_add (a^(n+1))] at h
    rw [Nat.pow_succ _ (n+1),Nat.succ_mul,Nat.add_mul (n*b)]
    rw [Nat.mul_comm b] -- reorder the last term
    rw [show n.succ = n+1 from rfl] at h
    omega

private theorem lower (a b n : Nat) :
    (a+n*b)*a^n ≤ a*(a+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    have g := Nat.mul_le_mul_left (a*b) (Nat.pow_le_pow_left (Nat.le_add_right a b) n)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,← Nat.add_assoc,Nat.add_mul (a+n*b),
      Nat.mul_add (_^n),Nat.mul_add a]
    apply Nat.add_le_add
    · simpa only [Nat.mul_assoc] using h
    · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using g

theorem success {w r k : Nat} (pos : 0 < w) (small : 120*k*r ≤ w) :
    (w+15*r)^(120*k) ≤ 2^30*w^(120*k) := by
  have h := upper w (15*r) (4*k)
  have g : 2*(4*k*(15*r)) ≤ w := by
    rw [Nat.mul_left_comm (4*k), Nat.mul_assoc 4]
    rw [Nat.mul_assoc 120] at small
    omega
  have l := Nat.mul_le_mul_right ((w+15*r)^(4*k)) g
  rw [Nat.mul_assoc 2] at l
  rw [Nat.pow_succ, Nat.mul_comm _ w] at h
  have s : (w+15*r)^(4*k) ≤ 2*w^(4*k) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    omega
  have v := Nat.pow_le_pow_left s 30
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,show 4*k*30 = 120*k by omega] at v
  exact v

theorem failure {w r K : Nat} (pos : K > 0) (large : w+r ≤ K*r) :
    2*w^K ≤ (w+r)^K := by
  by_cases p : w = 0
  · subst w
    cases K with
    | zero => omega
    | succ n => simp
  have h := lower w r K
  have g := Nat.mul_le_mul_right (w^K) (show 2*w ≤ w+K*r by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero p)
  rw [← Nat.mul_assoc,Nat.mul_comm w 2]
  exact Nat.le_trans g h

/-- Initial record bits, rows finished, probes that refuted a tail,
and current total weight. A blank row finishes with r = 0. -/
inductive Trace (k s : Nat) : Nat → Nat → Nat → Prop
  | start {w} (menu : w ≤ 2^s) : Trace k s 0 0 w
  | miss {m f w r} (prev : Trace k s m f (w+r)) (heavy : w+r ≤ 120*k*r) :
      Trace k s m (f+1) w
  | done {m f w r} (prev : Trace k s m f w) (pos : 0 < w) (light : 120*k*r ≤ w) :
      Trace k s (m+1) f (w+15*r)

theorem budget {k s m f w : Nat} (pos : 0 < k) (t : Trace k s m f w) :
    2^f * w^(120*k) ≤ 2^(s*(120*k)+30*m) := by
  induction t with
  | start a =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.pow_mul 2 s]
    exact Nat.pow_le_pow_left a _
  | @miss m f w r _ large ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (failure (by omega) large)) ih
  | @done m f w r _ p l ih =>
    apply Nat.le_trans (Nat.mul_le_mul_left _ (success p l))
    rw [Nat.mul_left_comm,show s*(120*k)+30*(m+1) = 30+(s*(120*k)+30*m) by omega,
      Nat.pow_add]
    exact Nat.mul_le_mul_left _ ih

theorem pass {k s m f w h : Nat} (pos : 0 < k) (t : Trace k s m f w)
    (rows : m ≤ 2*k*s) (record : 16^h ≤ w) :
    8*h ≤ 3*s ∧ m+f ≤ 182*k*s := by
  have a := Nat.le_trans (Nat.mul_le_mul_left (2^f)
    (Nat.pow_le_pow_left record (120*k))) (budget pos t)
  rw [show 16 = 2^4 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  rw [Nat.mul_comm s,Nat.mul_comm h,Nat.mul_assoc 120 k h,
    Nat.mul_assoc 120 k s] at b
  rw [Nat.mul_assoc] at rows
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm, Nat.mul_left_comm k 3]
    omega
  · rw [Nat.mul_assoc]; omega

end LinearMatroid.DirectedProbe
