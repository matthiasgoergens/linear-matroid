import LinearMatroid.FaceBudget

/-! Survival of a common face under repeated random tests.
The potential is zero at failure, between one and two otherwise.
A finite weighted average is abstracted by its linearity and positivity. -/
namespace LinearMatroid.FaceSurvival

structure Mean (α : Type) where
  avg : (α → Rat) → Rat
  const : ∀ c, avg (fun _ => c) = c
  mono : ∀ f g, (∀ x, f x ≤ g x) → avg f ≤ avg g
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ (c : Rat) f, avg (fun x => c * f x) = c * avg f

variable {α σ : Type}

private theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg h h
  grind

theorem drift (P : Mean α) (x next : α → Rat) (v b : Rat)
    (cap : v ≤ 2) (pos : 0 ≤ b) (hard : b ≤ P.avg x)
    (drop : ∀ a, next a + x a * x a ≤ v) :
    P.avg next ≤ (1 - b*b/2) * v := by
  have h := P.mono (fun a => next a + x a * x a) (fun _ => v) drop
  rw [P.add,P.const] at h
  have j := P.mono (fun a => (2*b)*x a) (fun a => x a*x a + b*b)
    (by intro a; have := sq (x a - b); grind)
  rw [P.scale,P.add,P.const] at j
  have u := Rat.mul_le_mul_of_nonneg_left hard (show 0 ≤ 2*b by grind)
  have w := Rat.mul_le_mul_of_nonneg_left cap (sq b)
  grind

def survive (P : Mean α) (step : σ → α → σ) (alive : σ → Rat) :
    Nat → σ → Rat
  | 0, s => alive s
  | k+1, s => P.avg (fun a => survive P step alive k (step s a))

theorem tail (P : Mean α) (step : σ → α → σ) (alive v : σ → Rat)
    (x : σ → α → Rat) (b : Rat) (lo : 0 ≤ b) (hi : b ≤ 1)
    (dom : ∀ s, alive s ≤ v s) (cap : ∀ s, v s ≤ 2)
    (hard : ∀ s, v s = 0 ∨ b ≤ P.avg (x s))
    (drop : ∀ s a, v (step s a) + x s a * x s a ≤ v s)
    (k : Nat) (s : σ) :
    survive P step alive k s ≤ (1 - b*b/2)^k * v s := by
  induction k generalizing s with
  | zero => simpa [survive] using dom s
  | succ k ih =>
    have d : P.avg (fun a => v (step s a)) ≤ (1 - b*b/2) * v s := by
      rcases hard s with z | h
      · have t := P.mono (fun a => v (step s a)) (fun _ => (0:Rat))
          (by intro a; have := drop s a; have := sq (x s a); grind)
        simpa [P.const,z] using t
      exact drift P (x s) _ _ b (cap s) lo h (drop s)
    have pos : 0 ≤ 1 - b*b/2 := by
      have := Rat.mul_le_mul_of_nonneg_left hi lo
      grind
    rw [survive,Rat.pow_succ,Rat.mul_assoc]
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left d (Rat.pow_nonneg pos))
    rw [← P.scale]
    exact P.mono _ _ (fun a => ih (step s a))

end LinearMatroid.FaceSurvival
