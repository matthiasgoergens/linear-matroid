import LinearMatroid.ContextSuspend

/-! A contraction with a small set of possible free winners. -/
namespace LinearMatroid.MajorityCore
open Classical LocalOrder Freeze ContextSuspend
variable {α : Type}

theorem reduce (M : Rank α) (C U : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (cover : ∀ x t, (∃ a, xs = a ++ x::t) → pick M C allItems x t → U x)
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) :
    (pick M C allItems x t ↔ pick M C U x t) ∧
    (pick M C U x t → takeItem M allItems x t) := by
  have sub (y : α) (s : List α) (p : ∃ a, xs = a ++ y::s) (h : pick M C allItems y s) :
      pick M C U y s := by
    refine ⟨cover y s p h, Rank.smaller ?_ h.2⟩
    exact fun z hz => hz.imp_right fun a => ⟨a.1,trivial⟩
  have eq := total M C allItems xs
  rw [show pool C allItems xs = allItems by funext y; simp [pool,seen,full,allItems]] at eq
  have b := Nomination.pool_bound M C U xs full
  have same := exact_at sub (by omega) x t pos
  exact ⟨same,fun h => ⟨trivial,Rank.smaller (fun _ e => Or.inr e) (same.mpr h).2⟩⟩

theorem possible (M : Rank α) (C : Mask α) (D : α → Mask α) (x : α) (t : List α)
    (known : ∀ y, D x y → y ∈ t) (win : pick M C allItems x t) :
    ¬ skip M D C x := by
  intro h
  exact Nat.not_lt_of_ge h (Rank.smaller (A := join C (D x))
    (fun y e => e.imp_right (fun d => ⟨known y d,trivial⟩)) win.2)

/-- Charge the core at its corank and the remaining problem at its rank.
The parameters can also be totals with a common denominator. -/
theorem gain (n r w h d : Nat) (pos : 0 < d) (margin : d*h + r ≤ d*w) (fits : w ≤ r)
    (size : w ≤ n) :
    (w+h + 2*d*h) + (n-w + 2*d*(r-w)) + r ≤ n + 2*d*r := by
  rw [Nat.mul_sub, Nat.mul_assoc 2 d h]
  have e := Nat.mul_le_mul_left (2*d) fits
  rw [Nat.mul_assoc 2 d w, Nat.mul_assoc 2 d r] at *
  have t := Nat.mul_le_mul_left d fits
  have hw := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ r) margin) pos
  omega

theorem sparse (n r sample kept a b d : Nat)
    (small : 4*(2*d+2)*r ≤ n) (half : 2*sample ≤ n)
    (filter : kept ≤ 2*r) (rank₁ : a ≤ r) (rank₂ : b ≤ r) :
    4*((sample + 2*d*a) + (kept + 2*d*b)) + n ≤ 4*(n + 2*d*r) := by
  have := Nat.mul_le_mul_left (2*d) rank₁
  have := Nat.mul_le_mul_left (2*d) rank₂
  rw [Nat.mul_assoc 4, Nat.add_mul] at small
  omega

theorem balance (n r c w u s : Nat) (split : n = s + u) (rank : r = c + w) :
    2*w + n + 2*c = u + s + 2*r := by omega

end LinearMatroid.MajorityCore
