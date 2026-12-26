import LinearMatroid.MajorityCore

/-! Approximate auxiliary optima and a residual of prescribed rank. -/
namespace LinearMatroid.NoisyCore
open Classical LocalOrder Freeze Noisy
noncomputable section
variable {α : Type}

/-- Contract a possibly dependent prediction and truncate to the remaining budget. -/
def residual (M : Rank α) (Y : Mask α) (k : Nat) (xs : List α)
    (full : ∀ x, x ∈ xs) : Rank α where
  r A := min k (M.r (join Y A) - M.r Y)
  zero := by simp [show join Y (fun _ => False) = Y by funext x; simp [join]]
  step x A := by
    rw [show join Y (add x A) = add x (join Y A) by funext y; simp [join,add]; grind]
    have := M.step x (join Y A)
    omega
  diminish x A B sub := by
    have mono : M.r (join Y A) ≤ M.r (join Y B) := by
      have h := total M (join Y A) (join Y B) xs
      rw [show pool (join Y A) (join Y B) xs = join Y B by
        funext y; have := sub y; simp [pool,seen,join,full]; grind] at h
      omega
    rw [show join Y (add x A) = add x (join Y A) by funext y; simp [join,add]; grind,
        show join Y (add x B) = add x (join Y B) by funext y; simp [join,add]; grind]
    have base := total M Y A xs
    rw [show pool Y A xs = join Y A by funext y; simp [pool,seen,join,full]] at base
    have := M.diminish x (join Y A) (join Y B) (fun y h => h.imp_right (sub y))
    have := M.step x (join Y A)
    have := M.step x (join Y B)
    omega

theorem remaining (M : Rank α) (Y : Mask α) (w : Nat) (xs : List α)
    (full : ∀ x, x ∈ xs) (bound : M.r Y ≤ w) :
    (residual M Y (M.r allItems - w) xs full).r (fun x => ¬ Y x) = M.r allItems - w := by
  simp only [residual]
  rw [show join Y (fun x => ¬ Y x) = allItems by funext x; simp [join,allItems]; exact Classical.em _]
  omega

theorem lift (M : Rank α) (Y : Mask α) (k : Nat) (xs : List α)
    (full : ∀ x, x ∈ xs) (x : α) (t : List α)
    (p : takeItem (residual M Y k xs full) (fun z => ¬ Y z) x t) :
    takeItem M allItems x t := by
  have h := p.2
  simp only [residual] at h
  rw [show join Y (add x (seen (fun z => ¬ Y z) t)) =
      add x (join Y (seen (fun z => ¬ Y z) t)) by funext y; simp [join,add]; grind] at h
  refine ⟨trivial, Rank.smaller (B := join Y (seen (fun z => ¬ Y z) t)) ?_ (by omega)⟩
  intro y hy
  by_cases a : Y y
  · exact Or.inl a
  exact Or.inr ⟨hy.1,a⟩

theorem errors (M : Rank α) (Y Z : Mask α) (k : Nat) (xs : List α)
    (full : ∀ x, x ∈ xs) (F : α → List α → Prop) :
    mistakes (join Y Z) (takeItem M allItems) xs ≤
      mistakes Y F xs + tally (fun x t => F x t ∧ ¬ takeItem M allItems x t) xs +
      mistakes Z (takeItem (residual M Y k xs full) (fun z => ¬ Y z)) xs := by
  let l := xs
  let P := takeItem (residual M Y k l full) (fun z => ¬ Y z)
  have sub (x : α) (t : List α) : P x t → takeItem M allItems x t := lift M Y k l full x t
  suffices ∀ s, mistakes (join Y Z) (takeItem M allItems) s ≤
      mistakes Y F s + tally (fun x t => F x t ∧ ¬ takeItem M allItems x t) s +
      mistakes Z P s from this l
  intro s
  induction s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := sub x t
    simp only [mistakes,tally,join] at ih ⊢
    grind

theorem restriction (M : Rank α) (U : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => takeItem M U x t ∧ ¬ takeItem M allItems x t) xs +
      tally (fun x t => U x ∧ takeItem M allItems x t) xs = M.r U := by
  have eq := greedy_rank M U xs
  rw [show seen U xs = U by funext y; simp [seen,full]] at eq
  rw [← eq]
  clear eq full
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have h : U x ∧ takeItem M allItems x t ↔ takeItem M U x t ∧ takeItem M allItems x t :=
      ⟨fun p => ⟨restrict_take (fun _ _ => trivial) p.1 p.2,p.2⟩,fun p => ⟨p.1.1,p.2⟩⟩
    simp only [tally]
    grind

end

-- The variables can include a common denominator for expectations.
theorem debit (n r w h e d : Nat) (pos : 0 < d) (fits : w ≤ r) (half : 2*r ≤ n)
    (margin : d*h + 12*d*e + r ≤ d*w) :
    (w+h + 96*d*h) + (n-w + 96*d*(r-w)) + 1152*d*e + 95*r ≤ n + 96*d*r := by
  have hw := Nat.le_of_mul_le_mul_left (show d*h ≤ d*w by omega) pos
  have := Nat.mul_le_mul_left d fits
  rw [Nat.mul_sub]
  simp only [Nat.mul_assoc] at *
  omega

theorem terminal (n r d : Nat) (sparse : 1152*d*r ≤ n) :
    1152*d*r + 96*d*r ≤ n + 96*d*r := by omega

theorem root (n r e d : Nat) (pos : 0 < d) (half : 2*r ≤ n)
    (charged : 1152*d*e ≤ n+96*d*r) : 1152*e ≤ 49*n := by
  have a : n ≤ d*n := by simpa using Nat.mul_le_mul_right n pos
  have b := Nat.mul_le_mul_left d half
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_assoc, Nat.mul_left_comm d 2, Nat.mul_left_comm d 1152,
    Nat.mul_left_comm d 49] at *
  omega

theorem repair (n e m : Nat) (pred : 1152*e ≤ 49*n)
    (square : 7*m ≤ 4*n + 70*e) : 4032*m ≤ 4019*n := by omega

theorem price (w h hits : Nat) (le : hits ≤ w) :
    (w : Int) - h - 12*((w-hits : Nat) : Int) = 12*(hits : Int) - 10*w - (w+h : Nat) := by
  omega

end LinearMatroid.NoisyCore
