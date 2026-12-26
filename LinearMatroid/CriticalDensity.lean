import LinearMatroid.NoisyCore

/-! Cost and rank certificates for the critical density reduction. -/
namespace LinearMatroid.CriticalDensity
open Classical Noisy LocalOrder
noncomputable section
variable {α : Type}

-- Keep the first k greedy winners, with the same order.
def cap (M : Rank α) (k : Nat) (xs : List α) (full : ∀ x, x ∈ xs) : Rank α :=
  NoisyCore.residual M (fun _ => False) k xs full

theorem capped (M : Rank α) (k : Nat) (xs : List α) (full : ∀ x, x ∈ xs) (A : Mask α) :
    (cap M k xs full).r A = min k (M.r A) := by
  simp [cap,NoisyCore.residual,M.zero,
    show Freeze.join (fun _ => False) A = A by funext x; simp [Freeze.join]]

theorem survives (M : Rank α) (k : Nat) (xs : List α) (full : ∀ x, x ∈ xs)
    (x : α) (t : List α) (h : takeItem (cap M k xs full) allItems x t) :
    takeItem M allItems x t := by
  have e := h.2
  rw [capped,capped] at e
  exact ⟨trivial,by omega⟩

-- The error cost can be paid once even if the proposed winners overlap
-- the projection's errors in an arbitrary way.
theorem transfer (G F H : α → List α → Prop) (W : Mask α) (xs : List α)
    (sub : ∀ x t, H x t → F x t) :
    mistakes W G xs ≤ mistakes W H xs + tally (fun x t => F x t ∧ ¬ G x t) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := sub x t
    simp only [mistakes,tally] at ih ⊢
    grind

theorem contract (M : Rank α) (C : Mask α) (x : α) (t : List α)
    (win : pick M C (fun y => ¬ C y) x t) : takeItem M allItems x t := by
  refine ⟨trivial,Rank.smaller ?_ win.2⟩
  intro y h
  by_cases a : C y
  · exact Or.inl a
  exact Or.inr ⟨h.1,a⟩

end

theorem floor_preserved (a b k m n r : Nat)
    (density : a*m ≤ b*r) (size : m ≤ n) (budget : a*n ≤ b*k) :
    a*m ≤ b*min k r := by
  have := Nat.mul_le_mul_left a size
  cases Nat.le_total k r with
  | inl h => rw [Nat.min_eq_left h]; omega
  | inr h => rw [Nat.min_eq_right h]; omega

theorem trim (a b c rc x rx : Nat)
    (best : a*(c+x) + b*rc ≤ a*c + b*rx) :
    a*x ≤ b*(rx-rc) := by
  rw [Nat.mul_sub]
  rw [Nat.mul_add] at best
  omega

theorem mass (a b c rc u w : Nat)
    (best : b*rc ≤ a*c) (rank : w ≤ rc+u) :
    b*w ≤ a*(c+u) + b*u := by
  have := Nat.mul_le_mul_left b rank
  rw [Nat.mul_add] at this
  rw [Nat.mul_add]
  omega

theorem boost (w m u e score b s : Rat)
    (pos : 0 ≤ s) (retained : w ≤ b*m + u)
    (pay : s*u ≤ score + 24*e) :
    s*(w-b*m) ≤ score + 24*e := by
  have := Rat.mul_nonneg pos (show 0 ≤ b*m+u-w by grind)
  grind

theorem complement (n r m w outside loss : Rat)
    (outsideSize : m + outside = n) (rank : r ≤ w+loss)
    (b : Rat) (dense : b*n ≤ r) :
    b*outside ≤ (w-b*m) + loss := by
  have := congrArg (fun z => b*z) outsideSize
  grind

theorem quarter (n q w bad score : Rat) (large : n ≤ 4*q) (pos : 0 ≤ score)
    (pay : score*q ≤ w-24*bad) :
    score*n ≤ 4*w-96*bad := by
  have := Rat.mul_nonneg pos (show 0 ≤ 4*q-n by grind)
  grind

theorem threshold (a b m n r w : Nat) (smaller : m ≤ n)
    (old : a*m ≤ b*r) (gap : w*n ≤ a*n + b) :
    w*m ≤ b*(r+1) := by
  by_cases h : w ≤ a
  · have := Nat.mul_le_mul_right m h
    rw [Nat.mul_add]; omega
  · have h₁ := Nat.mul_le_mul_left (w-a) smaller
    rw [Nat.sub_mul,Nat.sub_mul] at h₁
    rw [Nat.mul_add]; omega

theorem square (n misses child : Nat) (errors : 24*misses ≤ n)
    (repair : 7*child ≤ 4*n + 70*misses) : 84*child ≤ 83*n := by omega

theorem plateau (gain price effort slack : Rat)
    (best : gain - price*effort ≤ slack) (budget : price*effort ≤ slack) :
    gain ≤ 2*slack := by grind

end LinearMatroid.CriticalDensity
