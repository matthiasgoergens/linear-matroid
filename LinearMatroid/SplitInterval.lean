import LinearMatroid.SplitRun

/-!
The interval test of the simulator.

A node `q` of the binary tree of words of length `H` is a prefix of
the word of `r` exactly when `r` lies in the interval of `q`.  The
simulator in `SplitRun.lean` decides the right-hand side with two
comparisons against anchors.
-/
namespace LinearMatroid.Runnable

theorem bits_step (v c P : Nat) : (2 * v + c) * P = v * (P * 2) + c * P := by
  rw [Nat.add_mul, Nat.mul_comm P 2, ← Nat.mul_assoc, Nat.mul_comm v 2]

theorem bits_acc (q : List Bool) : ∀ v : Nat,
    q.foldl (fun v b => 2 * v + (if b then 1 else 0)) v = v * 2 ^ q.length + bitsValue q := by
  induction q with
  | nil => intro v; simp [bitsValue]
  | cons c q ih =>
    intro v
    have a := ih (2 * v + (if c then 1 else 0))
    have b := ih (2 * 0 + (if c then 1 else 0))
    have e := bits_step v (if c then 1 else 0) (2 ^ q.length)
    have z := bits_step 0 (if c then 1 else 0) (2 ^ q.length)
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ, bitsValue] at *
    omega

theorem bits_cons (c : Bool) (q : List Bool) :
    bitsValue (c :: q) = (if c then 1 else 0) * 2 ^ q.length + bitsValue q := by
  have a := bits_acc q (2 * 0 + (if c then 1 else 0))
  unfold bitsValue at *
  simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add] at *
  exact a

theorem bits_lt (q : List Bool) : bitsValue q < 2 ^ q.length := by
  induction q with
  | nil => simp [bitsValue]
  | cons c q ih =>
    rw [bits_cons, List.length_cons, Nat.pow_succ]
    cases c <;> simp <;> omega

/-- `q` is a prefix of the word of `r` iff `r` is in the interval of `q`. -/
theorem interval : ∀ (H r : Nat) (q : List Bool), r < 2 ^ H → q.length ≤ H →
    (q <+: wordBits r H ↔
      bitsValue q * 2 ^ (H - q.length) ≤ r ∧
      r < bitsValue q * 2 ^ (H - q.length) + 2 ^ (H - q.length)) := by
  intro H
  induction H with
  | zero =>
    intro r q hr hq
    have : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [wordBits, bitsValue] at *
    omega
  | succ H ih =>
    intro r q hr hq
    cases q with
    | nil =>
      simp [bitsValue]
      exact hr
    | cons c q =>
      have hq' : q.length ≤ H := by
        simp only [List.length_cons] at hq
        omega
      have lt := bits_lt q
      have full : 2 ^ q.length * 2 ^ (H - q.length) = 2 ^ H := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have top : (bitsValue q + 1) * 2 ^ (H - q.length) ≤ 2 ^ q.length * 2 ^ (H - q.length) :=
        Nat.mul_le_mul_right _ lt
      rw [Nat.add_mul, Nat.one_mul, full] at top
      have sub : H + 1 - (c :: q).length = H - q.length := by
        simp only [List.length_cons]
        omega
      rw [sub, bits_cons, Nat.add_mul, Nat.mul_assoc, full]
      rw [Nat.pow_succ] at hr
      by_cases hb : 2 ^ H ≤ r
      · have i := ih (r - 2 ^ H) q (by omega) hq'
        simp only [wordBits, hb, ↓reduceIte, List.cons_prefix_cons, i]
        cases c <;> simp <;> omega
      · have i := ih r q (by omega) hq'
        simp only [wordBits, hb, ↓reduceIte, List.cons_prefix_cons, i]
        cases c <;> simp <;> omega

end LinearMatroid.Runnable
