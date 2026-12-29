import LinearMatroid.GapLocalization
import LinearMatroid.Nomination

namespace LinearMatroid.StarGaps
open LocalOrder
variable {α : Type}

/-- Restoring a list of already spanned labels cannot kill a rank gain. -/
theorem restore (M : Rank α) (x : α) (A : Mask α) (ys : List α)
    (gain : M.r A < M.r (add x A))
    (span : ∀ y ∈ ys, M.r (add y A) ≤ M.r A) :
    M.r (pool A (fun _ => True) ys) < M.r (add x (pool A (fun _ => True) ys)) := by
  induction ys with
  | nil =>
    rw [show pool A (fun _ => True) [] = A by funext z; simp [pool,seen]]
    exact gain
  | cons y ys ih =>
    specialize ih (fun z hz => span z (by simp [hz]))
    let B := pool A (fun _ => True) ys
    have eq : pool A (fun _ => True) (y::ys) = add y B := by
      funext z
      simp [pool,seen,add,B,or_left_comm]
    rw [eq]
    have := M.diminish y A B (fun _ h => Or.inl h)
    have := span y (by simp)
    have e : add y (add x B) = add x (add y B) := by
      funext z
      simp [add,or_left_comm]
    have step := (M.step y (add x B)).1
    rw [e] at step
    change M.r B < M.r (add x B) at ih
    omega

/-- C is the other basis rows, A the local list, L the live ground.
Omitted live cheaper labels are spanned by C and cheaper local rows. -/
theorem nominate (M : Rank α) (C A L : Mask α) (x : α) (t : List α)
    (sub : Sub A L) (localWin : pick M C A x t)
    (span : ∀ y ∈ t, L y → ¬ A y →
      M.r (add y (pool C A t)) ≤ M.r (pool C A t)) :
    takeItem M L x t := by
  classical
  let ys := t.filter (fun y => decide (L y ∧ ¬ A y))
  have h := restore M x (pool C A t) ys localWin.2 (by
    intro y hy
    simp [ys] at hy
    exact span y hy.1 hy.2.1 hy.2.2)
  refine ⟨sub x localWin.1, Rank.smaller ?_ h⟩
  intro y hy
  by_cases a : A y
  · exact Or.inl (Or.inr ⟨hy.1,a⟩)
  · exact Or.inr ⟨by simp [ys,hy.1,hy.2,a],trivial⟩

/-- In each round every row's worth of local rank either yields a
distinct basis label or consumes a previously unused incidence. -/
theorem volume (r : Nat) (w left : Nat → Nat) (d : Nat)
    (step : ∀ j, j < d → r + left (j+1) ≤ w j + left j)
    (small : ∀ j, j < d → 2*w j ≤ r) :
    d*r + 2*left d ≤ 2*left 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    specialize ih (fun j hj => step j (by omega)) (fun j hj => small j (by omega))
    have := step d (by omega)
    have := small d (by omega)
    rw [Nat.succ_mul]
    omega

theorem progress (r : Nat) (w left h : Nat → Nat) (d z : Nat)
    (budget : 2*left 0 < d*r)
    (step : ∀ j, j < d → r + left (j+1) ≤ w j + left j)
    (suspend : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j < d → w j ≤ 95*h j + z) :
    r < 2*(96^d * (95*h 0 + z)) := by
  have b (i : Nat) (hi : i ≤ d) : 95*h i + z ≤ 96^i * (95*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have := suspend i hi
      have := score i hi
      rw [Nat.pow_succ, Nat.mul_comm (96^i), Nat.mul_assoc]
      omega
  apply Nat.lt_of_not_ge
  intro bad
  have v := volume r w left d step (by
    intro j hj
    have := score j hj
    have := b j (by omega)
    have := Nat.mul_le_mul_right (95*h 0 + z)
      (Nat.pow_le_pow_right (by decide : 0 < 96) (Nat.le_of_lt hj))
    omega)
  omega

end LinearMatroid.StarGaps
