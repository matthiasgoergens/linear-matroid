import LinearMatroid.SwingCover
import LinearMatroid.MixedPeel

/-! The price of a mixed tournament after exempting a hidden set.
The bank is a sum of clipped counts of labels at each width. -/
namespace LinearMatroid.SwingPeel

def countAt (t : Nat) (ds : List Nat) : Nat :=
  (ds.map (fun d => if t ≤ d then 1 else 0)).sum

def bank (m : Nat) (ds : List Nat) : Nat → Nat
  | 0 => m
  | t+1 => bank m ds t + min m (4 * countAt (t+1) ds)

theorem cap (m : Nat) (ds : List Nat) (n : Nat) :
    bank m ds n ≤ m + 4 * ds.sum := by
  induction ds with
  | nil =>
    suffices bank m [] n = m by simp [this]
    induction n with
    | zero => rfl
    | succ t ih => simp [bank, countAt, ih]
  | cons d ds ih =>
    have extra : bank m (d::ds) n ≤ bank m ds n + 4 * min n d := by
      clear ih
      induction n with
      | zero => simp [bank]
      | succ t ht =>
        simp only [bank, countAt, List.map_cons, List.sum_cons] at *
        split <;> omega
    simp only [List.sum_cons]
    omega

theorem monoCount (ds : List Nat) {i j : Nat} (le : i ≤ j) :
    countAt j ds ≤ countAt i ds := by
  induction ds with
  | nil => simp [countAt]
  | cons a ds ih =>
    simp only [countAt,List.map_cons,List.sum_cons] at *
    split <;> split <;> omega

/-- When one quarter of the live population is expensive, one
retirement pays a full width level for each occupied threshold. -/
theorem drop (m k n : Nat) (ds : List Nat)
    (heavy : k = 0 ∨ m+1 ≤ 4 * countAt k ds) :
    bank m ds n + 1 + min n k ≤ bank (m+1) ds n := by
  induction n with
  | zero => simp [bank]
  | succ t ih =>
    simp only [bank]
    by_cases h : t+1 ≤ k
    · have := monoCount ds h
      omega
    omega

/-- If the bank does not cover a tournament, at least a quarter
of the live population consists of unsorted cheap targets. -/
theorem dichotomy (m k n : Nat) (ds : List Nat) (unsorted light : Nat)
    (fit : k ≤ n) (chain : m+1 ≤ 2*unsorted)
    (split : unsorted ≤ light + countAt k ds) :
    bank m ds n + 1 + k ≤ bank (m+1) ds n ∨ m+1 ≤ 4*light := by
  by_cases h : m+1 ≤ 4 * countAt k ds
  · have := drop m k n ds (.inr h)
    omega
  omega

/-- In the cheap direction, at most one vertex is already sorted.
A uniformly sampled member is an unsorted exempt vertex with
probability at least one half. -/
theorem probe (h size hard sorted good : Nat)
    (large : 4 ≤ h) (width : h ≤ size) (few : hard < h/4)
    (chain : sorted ≤ 1) (cover : size ≤ hard + sorted + good) :
    size ≤ 2 * good := by omega

/-- Uniform choice among unsorted targets, then either the target
or one of its two tournaments (probabilities 1/2, 1/4, 1/4).
Each cheap target pays at least 1/8 in expectation. -/
theorem mass (u light easy other : Nat)
    (p : u ≤ 4*light) (q : light ≤ easy + other) :
    u ≤ 4*(4*easy + other) := by omega

/-- Units of 1/32 for the lower bound on expected probe gain.
A tournament with probability 1/h or a probe otherwise yields
at least 1/64 expected gain in either branch of the dichotomy. -/
theorem drift (h saved rate : Nat) (ok : 2 ≤ h)
    (either : 1 + h/4 ≤ saved ∨ 1 ≤ rate) :
    h ≤ 64*saved + 2*(h-1)*rate := by
  rcases either with a|b
  · omega
  have := Nat.mul_le_mul_left (2*(h-1)) b
  omega

end LinearMatroid.SwingPeel
