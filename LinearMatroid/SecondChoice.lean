import LinearMatroid.Nomination

namespace LinearMatroid.SecondChoice
open LocalOrder
variable {α : Type}

/-- After contracting all rows except a pair, the common first choice
adds rank over the other row. The second choice is parallel to that
row. Thus the two choices together raise rank by two. -/
theorem pivot (M : Rank α) (C : Mask α) (b w z : α)
    (first : M.r (add b C) < M.r (add w (add b C)))
    (second : M.r C < M.r (add z C))
    (parallel : M.r (add z (add b C)) = M.r (add b C)) :
    M.r (add w C) < M.r (add z (add w C)) := by
  have swap (x y : α) (A : Mask α) : add x (add y A) = add y (add x A) := by
    funext i; simp [add,or_left_comm]
  have v := M.step z (add w (add b C))
  have f : M.r (add z (add b C)) < M.r (add w (add z (add b C))) := by
    rw [swap w z]
    omega
  have g := Rank.smaller (M := M) (A := add z C)
    (fun y e => e.elim (fun d => .inl d) (fun d => .inr (.inr d))) f
  rw [swap w z] at g
  have := M.step w C
  omega

/-- Use the pair witness after releasing further rows. All cheaper
    competitors other than w lie in the closure of C. -/
theorem expose (M : Rank α) (C D A : Mask α) (b w z : α) (xs : List α)
    (first : M.r (add b C) < M.r (add w (add b C)))
    (second : M.r C < M.r (add z C))
    (parallel : M.r (add z (add b C)) = M.r (add b C))
    (sub : Sub D C) (eligible : A z)
    (cheap : ∀ y ∈ xs, A y → y ≠ w → M.r (add y C) = M.r C) :
    pick M D A z xs := by
  have h := pivot M C b w z first second parallel
  have aux (ys : List α) (hy : ∀ y ∈ ys, A y → y ≠ w → M.r (add y C) = M.r C) :
      M.r (pool (add w C) A ys) < M.r (add z (pool (add w C) A ys)) := by
    induction ys with
    | nil =>
      have e : pool (add w C) A [] = add w C := by funext y; simp [pool,seen]
      rw [e]; exact h
    | cons y ys ih =>
      have g := ih (fun i hi => hy i (by simp [hi]))
      by_cases e : A y ∧ y ≠ w
      · have eq : pool (add w C) A (y::ys) = add y (pool (add w C) A ys) := by
          funext i; simp [pool,seen,add]; grind
        rw [eq]
        have r := M.diminish y C (pool (add w C) A ys) (fun _ u => .inl (.inr u))
        rw [hy y (by simp) e.1 e.2] at r
        have s := M.step y (add z (pool (add w C) A ys))
        have ex : add y (add z (pool (add w C) A ys)) =
            add z (add y (pool (add w C) A ys)) := by
          funext i; simp [add,or_left_comm]
        rw [ex] at s
        omega
      · have eq : pool (add w C) A (y::ys) = pool (add w C) A ys := by
          funext i; simp [pool,seen,add]; grind
        rw [eq]
        exact g
  exact ⟨eligible,Rank.smaller (fun y u =>
    u.elim (fun d => .inl (.inr (sub y d))) (fun d => .inr d)) (aux xs cheap)⟩

/-- One round covers two positions, including the tied runner-up. -/
theorem bill (h v next z : Nat) (score : v ≤ 35*h+z) (growth : next ≤ h+2*v) :
    35*next+z ≤ 71*(35*h+z) := by omega

theorem rounds (h v : Nat → Nat) (z : Nat)
    (score : ∀ i, v i ≤ 35*h i+z) (growth : ∀ i, h (i+1) ≤ h i+2*v i)
    (q : Nat) : 2*v q ≤ 2*(71^q*(35*h 0+z)) := by
  have aux (i : Nat) : 35*h i+z ≤ 71^i*(35*h 0+z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, Nat.mul_comm (71^i), Nat.mul_assoc]
      have := bill _ _ _ _ (score i) (growth i)
      omega
  have := aux q
  have := score q
  omega

/-- Each heavily suspended block can pay for itself and two children. -/
theorem shelter (q h w : Nat) (paid : 4*h ≥ q) (localBound : w ≤ 3*q) :
    w ≤ 12*h := by omega

end LinearMatroid.SecondChoice
