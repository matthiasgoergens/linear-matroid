import Std

/-! Entropy accounting for a presentation by intervals.
Read the conditional divergences in reverse order. -/
namespace LinearMatroid.TightQuota

def windows (k : Nat) : List Rat → Rat
  | [] => 0
  | x :: xs => ((x :: xs).take k).sum + windows k xs

theorem step (k : Nat) (xs : List Rat) :
    windows (k+1) xs = xs.sum + windows k (xs.drop 1) := by
  induction xs with
  | nil => simp [windows]; decide +kernel
  | cons x xs ih =>
    have h : windows k xs = (xs.take k).sum + windows k (xs.drop 1) := by
      cases xs <;> simp [windows] <;> grind
    simp only [windows, List.take_succ_cons, List.sum_cons, List.drop_succ_cons,
      List.drop_zero, ih]
    grind

theorem congestion (k : Nat) (xs : List Rat) (pos : ∀ x ∈ xs, 0 ≤ x) :
    windows k xs ≤ (k : Rat) * xs.sum := by
  induction k generalizing xs with
  | zero =>
    induction xs <;> simp [windows] at * <;> grind
  | succ k ih =>
    rw [step]
    specialize ih (xs.drop 1) (fun x h => pos x (List.mem_of_mem_drop h))
    have aux : (xs.drop 1).sum ≤ xs.sum := by
      cases xs <;> simp at * <;> grind
    have := Rat.mul_nonneg (show 0 ≤ (k : Rat) from Rat.natCast_nonneg)
      (show 0 ≤ xs.sum - (xs.drop 1).sum by grind)
    simp only [Rat.natCast_add]
    grind

private theorem sqpos (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind

/-- The per-endpoint Cauchy bound. The local probability estimate
uses twice the squared excess over the product atom bound. -/
theorem excess (ps : List Rat) (d : Rat) (hd : 2*(ps.map (fun p => p*p)).sum ≤ d) :
    2 * ps.sum * ps.sum ≤ ps.length * d := by
  have cs (xs : List Rat) (a b : Rat) :
      0 ≤ a*a*(xs.map (fun p => p*p)).sum - 2*a*b*xs.sum + xs.length*b*b := by
    induction xs with
    | nil => simp; decide +kernel
    | cons x xs ih =>
      have := sqpos (a*x-b)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
      grind
  have := cs ps ps.length ps.sum
  cases ps with
  | nil => simp
  | cons x xs =>
    have hp : 0 < ((x::xs).length : Rat) := by
      have := Rat.natCast_nonneg (a := xs.length)
      simp; grind
    apply Rat.le_of_mul_le_mul_left _ hp
    have := Rat.mul_nonneg (sqpos ((x::xs).length : Rat))
      (show 0 ≤ d - 2*((x::xs).map (fun p => p*p)).sum by grind)
    grind

/-- The parallel-copy example with m = 2h. For a fresh exterior
of size s with overlap z, the number of errors is exactly the
exterior Hamming distance. -/
theorem copies (h s z : Nat) (hz : z ≤ h) (hs : z ≤ s) (hu : s + h - z ≤ 2*h) :
    (h-z) + (2*h - (3*h - s - (h-z))) = s + h - 2*z := by omega

/-- Positions start at one. Each entry is a position and the
cutoff (last winner or zero) in a layout containing this label. -/
def decode (exceptions : Bool) (rows : List (Nat × Nat)) : Bool :=
  !exceptions && rows.all (fun p => decide (p.1 ≤ p.2))

theorem recover (winner exceptions : Bool) (rows : List (Nat × Nat))
    (sound : winner = true → exceptions = false ∧ ∀ p ∈ rows, p.1 ≤ p.2)
    (witness : winner = false → exceptions = true ∨ ∃ p ∈ rows, p.2 < p.1) :
    decode exceptions rows = winner := by
  cases winner <;> simp [decode] at * <;> grind

end LinearMatroid.TightQuota
