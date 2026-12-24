import Std

/-! Accounting for sampled graph orientation, in common integer units. -/
namespace LinearMatroid.GraphEntropy

/-- Sum the last-coordinate bounds in chain rule order. -/
theorem leaveOneOut (costs : List (Nat × Nat))
    (h : ∀ p ∈ costs, p.1 ≤ p.2) :
    (costs.map Prod.fst).sum ≤ (costs.map Prod.snd).sum := by
  induction costs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Heavy child at the first crossing in a candidate trie. -/
theorem split (m parent child other : Nat)
    (sum : parent = child + other) (heavy : other ≤ child)
    (before : 3*m < 4*parent) (after : 4*child ≤ 3*m) :
    4*(m-child) ≤ 3*m ∧ 4*child ≤ 3*m := by omega

theorem halve (m a b c : Nat)
    (x : 4*a ≤ 3*m) (y : 4*b ≤ 3*a) (z : 4*c ≤ 3*b) :
    2*c ≤ m := by omega

/-- Pilot and repair rectangles, then the failed induced graph. -/
theorem volume (n a b f g H k : Nat)
    (ha : 32*a ≤ n) (hb : 32*b ≤ n)
    (hf : k*f ≤ 32*H) (hg : k*g ≤ 32*H)
    (hk : 256*H ≤ k*n) (pos : 0 < k) :
    2*((a+b)+(a+f)+g) ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have u := Nat.mul_le_mul_left k ha
  have v := Nat.mul_le_mul_left k hb
  rw [Nat.mul_left_comm] at u v
  rw [Nat.mul_left_comm]
  simp only [Nat.mul_add]
  omega

/-- Depth budget including final sorting at rate l per vertex. -/
theorem budget (n H children childH work l d : Nat)
    (shrink : 2*children ≤ n) (chain : childH ≤ H)
    (localCost : work ≤ n + H) :
    2^(d+1)*(work + 2*children + d*childH) + 2*l*children ≤
      2^(d+1)*(2*n + (d+1)*H) + l*n := by
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left d chain
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.mul_comm 2 l, Nat.mul_assoc]
    exact Nat.mul_le_mul_left l shrink

/-- A script starts with positive integer mass. Each forecast charges
a whole number of bits rounded down. Intervening ordinary comparisons
can affect the forecasts without changing the mass. -/
inductive Forecast : Nat → Nat → Nat → Prop where
  | stop (m : Nat) : Forecast m m 0
  | step {m next last b s : Nat} (h : 2^b * next ≤ m)
      (tail : Forecast next last s) : Forecast m last (b+s)

theorem scripts {m last bits : Nat} (h : Forecast m last bits) :
    2^bits * last ≤ m := by
  induction h with
  | stop => simp
  | step h _ ih =>
    rw [Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) h

/-- A circuit that is still available cannot contain a queried pair. -/
theorem hit {α : Type} (old new : (α → Prop) → Prop)
    (asked : α → α → Prop) (large : (α → Prop) → Prop)
    (persist : ∀ C, new C → old C)
    (cover : ∀ C, old C → large C → ∃ x y, C x ∧ C y ∧ asked x y)
    (free : ∀ C, new C → ∀ x y, C x → C y → ¬ asked x y)
    (C : α → Prop) (live : new C) : ¬ large C := by
  intro h
  obtain ⟨x,y,hx,hy,e⟩ := cover C (persist C live) h
  exact free C live x y hx hy e

end LinearMatroid.GraphEntropy
