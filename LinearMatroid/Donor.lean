import Std

/-! Finite donor erasure. Row j counts shared blocks introduced so far.
Column r omits r blocks from the full experiment. -/
namespace LinearMatroid.Donor

def total (x : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total x n + x n

theorem telescope (x y d : Nat → Rat) (h : Nat)
    (step : ∀ r, r < h → y r - x r ≤ d (r+1) - d r) :
    total y h - total x h ≤ d h - d 0 := by
  induction h with
  | zero => simp [total]; grind
  | succ h ih =>
    specialize ih (fun i hi => step i (by omega))
    have := step h (by omega)
    simp only [total]
    grind

def path (f : Nat → Nat → Rat) (N j r : Nat) :=
  f (N-r-j) (min j (N-r))

theorem strip (f d : Nat → Nat → Rat) (N h : Nat) (cost : Rat)
    (loss : ∀ i j, i+j ≤ N → 0 ≤ d i j ∧ d i j ≤ cost)
    (erase : ∀ i j, i+j < N → f i (j+1) - f (i+1) j ≤ d i j - d (i+1) j) :
    ∀ j, j ≤ N → total (path f N j) h - total (path f N 0) h ≤ (j : Rat)*cost := by
  intro j
  induction j with
  | zero => intro; simp; grind
  | succ j ih =>
    intro hj
    specialize ih (by omega)
    let u := fun r => d (N-r-j) j
    have step : ∀ r, r < h →
        path f N (j+1) r - path f N j r ≤ u (r+1) - u r := by
      intro r _
      unfold path u
      by_cases hr : j < N-r
      · rw [Nat.min_eq_left (by omega : j+1 ≤ N-r), Nat.min_eq_left (by omega : j ≤ N-r),
            show N-(r+1)-j = N-r-(j+1) by omega,
            show N-r-j = N-r-(j+1)+1 by omega]
        exact erase _ _ (by omega)
      · rw [Nat.min_eq_right (by omega : N-r ≤ j+1), Nat.min_eq_right (by omega : N-r ≤ j),
            show N-r-(j+1) = 0 by omega, show N-r-j = 0 by omega,
            show N-(r+1)-j = 0 by omega]
        grind
    have z := telescope _ _ _ h step
    have a : u h ≤ cost := (loss _ j (by omega : N-h-j+j ≤ N)).2
    have b : 0 ≤ u 0 := (loss _ j (by omega : N-0-j+j ≤ N)).1
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]
    grind

theorem endpoint (f d : Nat → Nat → Rat) (N h : Nat) (cost gap : Rat)
    (loss : ∀ i j, i+j ≤ N → 0 ≤ d i j ∧ d i j ≤ cost)
    (erase : ∀ i j, i+j < N → f i (j+1) - f (i+1) j ≤ d i j - d (i+1) j)
    (near : ∀ r, r < h → gap ≤ f 0 (N-r) - f (N-r) 0) :
    (h : Rat)*gap ≤ (N : Rat)*cost := by
  have upper := strip f d N h cost loss erase N (by omega)
  suffices ∀ k, k ≤ h → (k : Rat)*gap ≤ total (path f N N) k - total (path f N 0) k from
    Rat.le_trans (this h (by omega)) upper
  intro k
  induction k with
  | zero => intro; simp [total]; grind
  | succ k ih =>
    intro hk
    specialize ih (by omega)
    have a : gap ≤ path f N N k - path f N 0 k := by
      unfold path
      rw [Nat.min_eq_right (by omega : N-k ≤ N), Nat.min_eq_left (by omega : 0 ≤ N-k),
          show N-k-N = 0 by omega, Nat.sub_zero]
      exact near k (by omega)
    simp only [total]
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]
    grind

end LinearMatroid.Donor
