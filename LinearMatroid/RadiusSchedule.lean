import Std

/-! Dyadic schedules for the absolute-error four-corner recurrence. -/
namespace LinearMatroid.RadiusSchedule

/-- At depth d, use p = 2^(-a), t = 2^y, target volume 2^(-x)
and next target volume 2^(-z). Each term fits half the next target. -/
def Fits (d x z a y : Nat) : Prop :=
  z + 2 ≤ x + a ∧ z + 2 + 2*d + a ≤ y

def saved (D : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => saved D d + (D-d)

theorem step (D d : Nat) (h : d < D) :
    Fits d (saved D d) (saved D (d+1)) (D-d+2) (saved D d + 2*D + 4) := by
  unfold Fits
  rw [saved]
  omega

theorem total (D d : Nat) (h : d ≤ D) :
    2 * saved D d + d*d = d*(2*D + 1) := by
  induction d with
  | zero => simp [saved]
  | succ d ih =>
    have e := ih (by omega)
    rw [saved, Nat.succ_mul d, Nat.mul_succ d d, Nat.succ_mul d]
    omega

theorem cutoff (D : Nat) : 2 * saved D D = D*(D+1) := by
  have h := total D D (Nat.le_refl _)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm D 2 D] at h
  rw [Nat.mul_succ]
  omega

/-- Even allowing both terms the whole next target, the log costs
telescope. The sum of these log costs controls the geometric mean. -/
theorem necessary (x a y : Nat → Nat) (start : x 0 = 0)
    (one : ∀ d, x (d+1) + 1 ≤ x d + a d)
    (two : ∀ d, x (d+1) + 1 + 2*d + a d ≤ y d) (D : Nat) :
    2*x D + D*(D+1) ≤ ((List.range D).map (fun i => y i - x i)).sum := by
  induction D with
  | zero => simp [start]
  | succ d ih =>
    have h := one d
    have g := two d
    rw [List.range_succ, List.map_append, List.sum_append, Nat.succ_mul d,
        Nat.mul_succ d (d+1)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
end LinearMatroid.RadiusSchedule
