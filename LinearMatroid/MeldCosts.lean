import Std

/-! Geometric rank charges for a sequence of sweeps. Only the
number of sweeps, the total batch size and a common upper bound
on heap sizes are needed. -/
namespace LinearMatroid.MeldCosts

/-- Charge the first m ranks starting at rank zero. -/
def ranks (n b m : Nat) : Nat :=
  ((List.range m).map (fun r => min (2*b+1) (n / 2^r))).sum

/-- An empty batch skips the sweep entirely. -/
def sweep (n b : Nat) : Nat :=
  if b = 0 then 0 else ranks n b (n+1)

@[simp] theorem sweep_zero (n : Nat) : sweep n 0 = 0 := by simp [sweep]

theorem ranks_succ (n b m : Nat) :
    ranks n b (m+1) = ranks n b m + min (2*b+1) (n / 2^m) := by
  simp [ranks,List.range_succ]

theorem ranks_mono {n n' m m' : Nat} (b : Nat) (hn : n ≤ n') (hm : m ≤ m') :
    ranks n b m ≤ ranks n' b m' := by
  induction m' generalizing m with
  | zero => have : m = 0 := by omega
            simp [this,ranks]
  | succ i ih =>
    rw [ranks_succ]
    by_cases e : m = i+1
    · rw [e,ranks_succ]
      have : n / 2^i ≤ n' / 2^i := Nat.div_le_div_right hn
      exact Nat.add_le_add (ih (Nat.le_refl _)) (by omega)
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem sweep_mono {n n' : Nat} (b : Nat) (h : n ≤ n') :
    sweep n b ≤ sweep n' b := by
  unfold sweep
  split
  · exact Nat.le_refl _
  · exact ranks_mono b h (by omega)

private theorem head_bound (n b m : Nat) : ranks n b m ≤ (2*b+1)*m := by
  induction m with
  | zero => simp [ranks]
  | succ m ih => rw [ranks_succ,Nat.mul_succ]; omega

/-- The unused tail budget after m ranks is twice the next floor.
Spending one floor and then halving it fits within this budget. -/
private theorem tail_bound (n b L m : Nat) (h : L ≤ m) :
    ranks n b m + 2*(n / 2^m) ≤ ranks n b L + 2*(n / 2^L) := by
  induction m with
  | zero => have : L = 0 := by omega
            simp [this]
  | succ i ih =>
    by_cases e : L = i+1
    · simp [e]
    have := ih (by omega)
    rw [ranks_succ,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    omega

theorem sweep_bound (n b L : Nat) :
    sweep n b ≤ 3*b*L + 2*(n / 2^L) := by
  unfold sweep
  split
  · exact Nat.zero_le _
  next nonzero =>
    have a := Nat.mul_le_mul_right L (by omega : 2*b+1 ≤ 3*b)
    by_cases h : L ≤ n+1
    · have := tail_bound n b L (n+1) h
      have := head_bound n b L
      omega
    · have := head_bound n b (n+1)
      have := Nat.mul_le_mul_left (2*b+1) (by omega : n+1 ≤ L)
      omega

theorem sum_bound (n L : Nat) (bs : List Nat) :
    (bs.map (sweep n)).sum ≤ 3*bs.sum*L + 2*bs.length*(n / 2^L) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := sweep_bound n b L
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,
      Nat.mul_one,Nat.mul_assoc] at *
    omega

theorem total_bound (n k d : Nat) (bs : List Nat) (hp : bs.length ≤ 2*k)
    (hd : bs.sum ≤ d) :
    (bs.map (sweep n)).sum ≤ 4*n + 3*d*(1 + Nat.log2 (k+1)) := by
  let L := (k+1).log2 + 1
  have h : k+1 < 2^L := Nat.lt_log2_self
  have x := Nat.mul_le_mul_right (n / 2^L) (by omega : 2*bs.length ≤ 4*2^L)
  rw [Nat.mul_assoc 4] at x
  have y := Nat.mul_div_le n (2^L)
  have z := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hd)
  have := sum_bound n L bs
  rw [Nat.add_comm 1]
  change _ ≤ 4*n + 3*d*L
  omega

end LinearMatroid.MeldCosts
