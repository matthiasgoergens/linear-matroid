import LinearMatroid.SampleCut

namespace LinearMatroid.BatchBases
open Classical
noncomputable section

/-- Over all fair coin strings of length d, record total light counts
and their second moment. A light label can be sampled (rank budget
decreases) or skipped. A nonlight label consumes its coin without
changing the budget. -/
inductive Scan : Nat → Nat → Nat → Nat → Prop where
  | done (r) : Scan 0 r 0 0
  | skip {d r x y u v} : Scan d r x y → Scan d r u v →
      Scan (d+1) r (x+u) (y+v)
  | light {d r x y u v} : Scan d r x y → Scan d (r+1) u v →
      Scan (d+1) (r+1) (2^(d+1)+x+u) (2^(d+1)+2*(x+u)+y+v)

theorem moments {d r x y : Nat} (s : Scan d r x y) :
    x ≤ 2^d*(2*r) ∧ y ≤ 2^d*(4*r*r+2*r) := by
  induction s with
  | done => simp
  | skip _ _ l h => rw [Nat.pow_succ]; constructor <;> grind
  | light _ _ l h => rw [Nat.pow_succ]; constructor <;> grind

variable {α : Type}

/-- Run in increasing order, tracking the actual sampled prefix. -/
def run (M : Rank α) : List α → Mask α → Nat × Nat
  | [], _ => (0,0)
  | x::xs, S =>
    let (a,b) := run M xs (add x S)
    let (u,v) := run M xs S
    if M.r S < M.r (add x S) then
      (2^(xs.length+1)+a+u, 2^(xs.length+1)+2*(a+u)+b+v)
    else (a+u,b+v)

theorem valid (M : Rank α) (R : Nat) (cap : ∀ S, M.r S ≤ R)
    (xs : List α) (S : Mask α) :
    Scan xs.length (R-M.r S) (run M xs S).1 (run M xs S).2 := by
  induction xs generalizing S with
  | nil => exact .done _
  | cons x xs ih =>
    have l := ih (add x S)
    have r := ih S
    have := M.step x S
    have := cap (add x S)
    simp only [run, List.length_cons]
    by_cases h : M.r S < M.r (add x S)
    · simp only [h]
      have e : R-M.r S = R-M.r (add x S) + 1 := by omega
      rw [e] at r ⊢
      exact .light l r
    · simp only [h]
      rw [show M.r (add x S) = M.r S by omega] at l
      exact .skip l r

theorem lightBound (M : Rank α) (R : Nat) (cap : ∀ S, M.r S ≤ R) (xs : List α) :
    let v := run M xs (fun _ => False)
    v.1 ≤ 2^xs.length*(2*R) ∧ v.2 ≤ 2^xs.length*(4*R*R+2*R) := by
  simpa [M.zero] using moments (valid M R cap xs (fun _ => False))

end
end LinearMatroid.BatchBases

namespace LinearMatroid.BatchBases


/-- Number of coin tables in which exactly one out of k+1 witnesses
survives j independent fair thinnings. Each nonsurvivor has any
history except the all-heads history. This also counts the total
errors from missing every witness on the last thinning, by flipping
the last coin of the distinguished missed witness. -/
def one (k j : Nat) := (k+1)*(2^j-1)^k

/-- Singleton occupancy at levels 0 through j-1, over all j columns
of a coin table. -/
def singles (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2^(k+1) * (singles k j + one k j)

/-- A singleton becomes empty with probability one half. -/
theorem singletonBound (k j : Nat) :
    singles k j ≤ 2*(2^j-1)^(k+1) := by
  induction j with
  | zero => simp [singles]
  | succ j ih =>
    let a := 2*(2^j-1)
    have pos : 0 < 2^j := Nat.two_pow_pos _
    have eq : 2^(j+1)-1 = a+1 := by unfold a; rw [Nat.pow_succ]; omega
    have bound (t : Nat) : a^(t+1)+(t+1)*a^t ≤ (a+1)^(t+1) := by
      induction t with
      | zero => simp
      | succ t h =>
        have := Nat.mul_le_mul_right (a+1) h
        rw [Nat.pow_succ (a+1) (t+1)]
        rw [Nat.pow_succ a (t+1)]
        rw [Nat.pow_succ a t] at this ⊢
        grind
    rw [singles, eq]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _))
    have e : 2^(k+1) * (2*(2^j-1)^(k+1) + one k j) =
        2*(a^(k+1)+(k+1)*a^k) := by
      unfold a one
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ 2 k]
      grind
    rw [e]
    exact Nat.mul_le_mul_left _ (bound k)

end LinearMatroid.BatchBases
