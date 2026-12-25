import LinearMatroid.LocalCut

/-! After a block prefix, all remaining blocks together can still
score the target wins except for a single rank charge. -/
namespace LinearMatroid.BlockOrder
open Classical LocalOrder LocalCut
noncomputable section
variable {α : Type}

/-- xs is the benchmark interleaving (expensive first), C is the
prefix already contracted, bs lists the remaining blocks. B is a
reference prediction. Each summand uses only the order in its block. -/
def score (M : Rank α) (xs : List α) (C B A : Mask α) :=
  tally (fun x t => ¬B x ∧ pick M C A x t) xs

theorem available (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C B : Mask α) (bs : List (Mask α)) (rest : ∀ x, side bs x ↔ ¬C x) :
    tally (fun x t => ¬B x ∧ takeItem M allItems x t) xs +
      tally (fun x t => C x ∧ B x ∧ takeItem M allItems x t) xs ≤
      (bs.map (score M xs C B)).sum + M.r C := by
  let Y := fun x t => ¬B x ∧ candidates M C bs x t
  have count (l : List (Mask α)) :
      tally (fun x t => ¬B x ∧ candidates M C l x t) xs ≤
        (l.map (score M xs C B)).sum := by
    induction l with
    | nil =>
      suffices ∀ ys, tally (fun x t => ¬B x ∧ candidates M C [] x t) ys = 0 by
        simp [this]
      intro ys
      induction ys <;> simp_all [candidates,tally]
    | cons A l ih =>
      have split (ys : List α) :
          tally (fun x t => ¬B x ∧ candidates M C (A::l) x t) ys ≤
          tally (fun x t => ¬B x ∧ pick M C A x t) ys +
          tally (fun x t => ¬B x ∧ candidates M C l x t) ys := by
        induction ys with
        | nil => exact Nat.le_refl _
        | cons x t h =>
          have e : candidates M C (A::l) x t ↔ pick M C A x t ∨ candidates M C l x t := by
            simp [candidates]
          simp only [tally,e]; grind
      rw [List.map_cons,List.sum_cons]
      exact Nat.le_trans (split xs) (Nat.add_le_add_left ih _)
  let G := takeItem M allItems
  let H := pick M C (side bs)
  have inc (x : α) (t : List α) (h : H x t) :
      G x t ∧ ¬C x ∧ candidates M C bs x t := by
    obtain ⟨A,m,a⟩ := h.1
    refine ⟨⟨trivial,Rank.smaller ?_ h.2⟩,(rest x).mp h.1,A,m,a,Rank.smaller ?_ h.2⟩
    · intro y u
      by_cases c : C y
      · exact .inl c
      exact .inr ⟨u.1,(rest y).mpr c⟩
    exact fun y u => u.imp_right (fun p => ⟨p.1,A,m,p.2⟩)
  have aux (ys : List α) :
      tally (fun x t => ¬B x ∧ G x t) ys +
      tally (fun x t => C x ∧ B x ∧ G x t) ys + tally H ys ≤
      tally Y ys + tally G ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have := inc x t
      simp only [tally,Y] at ih ⊢
      grind
  have h := total M C (side bs) xs
  have g := greedy_rank M allItems xs
  rw [show pool C (side bs) xs = allItems by
    funext x; simp [pool,seen,full,rest,allItems,Classical.em]] at h
  rw [show seen allItems xs = allItems by funext x; simp [seen,full]] at g
  have a := aux xs
  have z := count bs
  unfold G H Y at a
  omega

/-- The expected prefix slack is paid by the number of targets
already selected. Counts can be scaled by a common denominator. -/
theorem step (b m rem a nextA rankC src : Nat)
    (avail : rem*b + src ≤ m*rem*(nextA-a) + rankC)
    (slack : rankC ≤ src + m*a) (mon : a ≤ nextA) :
    rem*b + m*rem*a ≤ m*rem*nextA + m*a := by
  rw [Nat.mul_sub] at avail
  have := Nat.mul_le_mul_left (m*rem) mon
  omega

/-- a r is the accumulated score with r blocks remaining, scaled
by m and by a common denominator. -/
theorem segment (a : Nat → Nat) (b r : Nat) (pos : 0 < r)
    (k : Nat) (h : ∀ s, r < s → s ≤ r+k → s*b + s*a s ≤ s*a (s-1) + a s) :
    r * a (r+k) + r*k*b ≤ (r+k)*a r := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (fun s l u => h s l (by omega))
    have q := h (r+k+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at q
    have p : (r+k) * a (r+k+1) + (r+k+1)*b ≤ (r+k+1)*a (r+k) := by
      rw [Nat.succ_mul (r+k) (a _)] at q
      omega
    have u := Nat.mul_le_mul_left r p
    have v := Nat.mul_le_mul_left (r+k+1) ih
    rw [Nat.mul_add, Nat.mul_left_comm r (r+k+1) (a _)] at u
    rw [Nat.mul_add] at v
    have w := Nat.le_trans (Nat.add_le_add_left u ((r+k+1)*(r*k*b)))
      (by rw [Nat.add_comm ((r+k+1)*(r*k*b))]; exact v)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r+k by omega)
    have z := Nat.mul_le_mul_left (r*b) (Nat.le_succ (r+k))
    change (r+k) * (r * a (r+k+1) + r*(k+1)*b) ≤ (r+k)*((r+k+1)*a r)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at w z ⊢
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at w z ⊢
    omega

/-- Pad with empty blocks to 6^6 times a positive integer. Each of
six intervals leaves 5/6 of the preceding number of blocks. -/
theorem third (a : Nat → Nat) (b n : Nat) (pos : 0 < n)
    (h : ∀ s, 0 < s → s ≤ 46656*n → s*b + s*a s ≤ s*a (s-1) + a s) :
    46656*n*b ≤ 3*a (15625*n) := by
  have go (t : Nat) (lo : 0 < t) (hi : 6*t ≤ 46656*n) :
      5*a (6*t) + 5*(t*b) ≤ 6*a (5*t) := by
    have u := segment a b (5*t) (by omega) t (fun s l m => h s (by omega) (by omega))
    rw [show 5*t+t = 6*t by omega] at u
    apply Nat.le_of_mul_le_mul_left _ lo
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at u ⊢
    exact u
  have q1 := go (7776*n) (by omega) (by omega)
  have q2 := go (6480*n) (by omega) (by omega)
  have q3 := go (5400*n) (by omega) (by omega)
  have q4 := go (4500*n) (by omega) (by omega)
  have q5 := go (3750*n) (by omega) (by omega)
  have q6 := go (3125*n) (by omega) (by omega)
  simp only [← Nat.mul_assoc, Nat.reduceMul] at q1 q2 q3 q4 q5 q6
  rw [Nat.mul_assoc 46656]
  simp only [Nat.mul_assoc _ n b] at q1 q2 q3 q4 q5 q6
  omega
end
end LinearMatroid.BlockOrder
