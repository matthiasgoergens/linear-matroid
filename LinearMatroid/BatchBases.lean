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
