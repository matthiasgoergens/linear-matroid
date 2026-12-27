import LinearMatroid.SquareRepair

/-! Rank facts and scaled expectation accounting for THINNED_SQUARE.md. -/
namespace LinearMatroid.ThinnedSquare
open LocalOrder Freeze Classical
noncomputable section
variable {α : Type}

/-- Deleting losers preserves every decision even with dependent contractions. -/
theorem dropLosers (M : Rank α) (C A D : Mask α) (xs : List α)
    (sub : Sub D A)
    (keep : ∀ x t, (∃ a, xs = a ++ x::t) → pick M C A x t → D x) :
    ∀ x t, (∃ a, xs = a ++ x::t) → (pick M C A x t ↔ pick M C D x t) := by
  apply exact_at
  · intro x t pos h
    exact ⟨keep x t pos h, Rank.smaller
      (fun y hy => Or.imp_right (fun v => ⟨v.1,sub y v.2⟩) hy) h.2⟩
  have a := total M C A xs
  have d := total M C D xs
  have e : pool (pool C D xs) A xs = pool C A xs := by
    funext y
    simp only [pool,seen]
    have := sub y
    grind
  have w := total M (pool C D xs) A xs
  rw [e] at w
  omega

/-- A potential winner passes even when its own coin was off. -/
theorem survives (M : Rank α) (B U T D : Mask α) (sub : Sub D T)
    (x : α) (t : List α) (win : SquareRepair.corner M B U T x t) :
    M.r (seen (join B D) t) < M.r (add x (seen (join B D) t)) := by
  apply Rank.smaller _ (SquareRepair.release M B U T x t win).2
  exact fun y h => ⟨h.1,Or.imp_right (sub y) h.2⟩

def bit (p : Prop) : Nat := if p then 1 else 0

/-- Nine equally likely outcomes, grouped as absent, sampled without
a thinning ticket, and sampled with one. Promotion bypasses the ticket. -/
theorem coins (promote absent bare ticket : Prop)
    (yes : promote → absent ∧ bare ∧ ticket)
    (no : ¬promote → (absent ↔ bare) ∧ (bare ↔ ticket)) :
    6*bit absent + 2*bit bare + bit ticket + 6*(3*bit promote) =
      9*(2*bit (promote ∧ bare) + bit ticket) := by
  unfold bit
  grind

/-- u is the number of contracted rows, rU their rank. -/
theorem diagonal (a₁ b₁ a₂ b₂ r₁ r rU u s : Nat)
    (left : r₁ + b₁ = u + s + a₁)
    (right : r + b₂ = rU + s + a₂)
    (mono : r₁ ≤ r) (card : rU ≤ u) :
    a₁ + b₂ ≤ a₂ + b₁ := by omega

/-- Scale expectations to a common denominator. m counts sample labels,
f first survivors, t additional tickets, v final survivors before fixing errors. -/
theorem step (n m f t v i z h pay live : Nat)
    (sample : 3*m = n) (filters : f ≤ 3*i) (tickets : 3*t+i ≤ m)
    (paid : pay ≤ m+f+t) (biased : v+6*i = 9*z)
    (diag : z ≤ h) (residual : live+h ≤ v) :
    9*pay + 4*live ≤ 4*n + 32*h ∧ live ≤ 8*h := by omega

/-- Finite prefixes with unspent potential retained. -/
inductive Chain : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | stop (n k) : Chain n k n k 0 0
  | more {n k m j h p a b q w : Nat} (errors : j+h = k)
      (charge : 9*p + 4*m ≤ 4*n + 32*h) (size : m ≤ 8*h)
      (tail : Chain m j a b q w) : Chain n k a b (p+q) (m+w)

theorem telescope {n k a b q w : Nat} (trace : Chain n k a b q w) :
    9*q + 4*a + 32*b ≤ 4*n + 32*k ∧ w + 8*b ≤ 8*k := by
  induction trace with
  | stop => omega
  | more => omega

theorem margin (n k pay gap : Nat) (err : 32*k + gap ≤ 5*n)
    (volume : 9*pay ≤ 4*n + 32*k) : 9*pay + gap ≤ 9*n := by omega

/-- Auxiliary problem drift, multiplied by five. w,h,e are scaled
expected rank, corank and errors. -/
theorem auxiliary (d r w h e : Nat)
    (score : 5*r + 5*d*h + 32*d*e ≤ 5*d*w)
    (bound : h ≤ r) (errors : e ≤ r) :
    155*r + (2048*d+160)*e + 5*h + 320*d*h ≤ 320*d*w := by
  rw [Nat.add_mul]
  simp only [Nat.mul_assoc] at *
  omega

/-- With K expected misses, at least 96n units of slack remain in
the membership inequality scaled by the error coefficient. -/
theorem auxiliaryMargin (d n K : Nat)
    (budget : (2048*d+160)*K ≤ (5+160*d)*n) :
    32*((2048*d+160)*(2*K)) + 96*n ≤ 5*((2048*d+160)*n) := by
  rw [Nat.mul_left_comm (2048*d+160) 2 K]
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

end
end LinearMatroid.ThinnedSquare
