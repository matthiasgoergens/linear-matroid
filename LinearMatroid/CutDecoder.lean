/-
The three-choice decoder of CUT_BARRIER.md, without any matroid.

Rank slots are natural numbers and location `x` occupies the slots
`[x * w, (x + 1) * w)`.  A satellite with home location `A` sits at slot
`q` inside its destination location `z`.  The decoder follows the rank
tree along the interval that contains the whole of `A`, as long as the
satellite stays on the side of `A`.  It stops at the first cut that
splits `A` or separates the satellite from `A`.

`three_choices`: at the stopping cut `p` of the interval `[lo, hi)`,
either `A` and the location of `p` are siblings at the scale `b` of the
cube edge (so flipping that bit of `A` gives `z`), or `z` is the first
or the last location of `[lo, hi)`.

What is assumed and not proved here: that the reports let the decoder
follow this path (the intact-location argument of the note), and the
charging rule, which enters as the hypothesis `charged`.
-/
namespace LinearMatroid.CutDecoder

/-! ### Slots -/

/-- The whole span from `A` to `z` is inside `[lo, hi)`. -/
def Unbroken (aw zw w lo hi : Nat) : Prop :=
  lo ≤ aw ∧ lo ≤ zw ∧ aw + w ≤ hi ∧ zw + w ≤ hi

/-- `A` and the satellite are inside `[lo, hi)`, and the destination is
the first or the last location that `[lo, hi)` meets. -/
def Extreme (aw zw w q lo hi : Nat) : Prop :=
  lo ≤ aw ∧ aw + w ≤ hi ∧ lo ≤ q ∧ q < hi ∧
  ((zw ≤ lo ∧ lo < zw + w) ∨ (zw < hi ∧ hi ≤ zw + w))

/-- The cut at `p` keeps `A` whole and the satellite with it, on the left. -/
def StayLeft (aw w q p : Nat) : Prop := aw + w ≤ p ∧ q < p

/-- The same on the right. -/
def StayRight (aw q p : Nat) : Prop := p ≤ aw ∧ p ≤ q

/-- The cut at `p` splits `A` or separates the satellite from it. -/
def Stop (aw w q p : Nat) : Prop :=
  (aw < p ∧ p < aw + w) ∨ (aw + w ≤ p ∧ p ≤ q) ∨ (p ≤ aw ∧ q < p)

theorem trichotomy (aw w q p : Nat) : Stop aw w q p ∨ StayLeft aw w q p ∨ StayRight aw q p := by
  unfold Stop StayLeft StayRight
  omega

/-- The intervals the decoder passes through. -/
inductive Run (aw w q n : Nat) : Nat → Nat → Prop
  | root : Run aw w q n 0 n
  | left {lo hi : Nat} (p : Nat) : Run aw w q n lo hi → lo < p → p < hi →
      StayLeft aw w q p → Run aw w q n lo p
  | right {lo hi : Nat} (p : Nat) : Run aw w q n lo hi → lo < p → p < hi →
      StayRight aw q p → Run aw w q n p hi

/-- Until the span is broken it is inside the interval; afterwards the
destination is an extreme location of the interval. -/
theorem run_inv (aw zw w q n : Nat) (ql : zw ≤ q) (qh : q < zw + w)
    (root : Unbroken aw zw w 0 n) (lo hi : Nat) (h : Run aw w q n lo hi) :
    Unbroken aw zw w lo hi ∨ Extreme aw zw w q lo hi := by
  induction h with
  | root => exact Or.inl root
  | left p _ _ _ stay ih =>
    unfold Unbroken Extreme StayLeft at *
    omega
  | right p _ _ _ stay ih =>
    unfold Unbroken Extreme StayRight at *
    omega

/-- At the stopping cut: the span was unbroken and this cut breaks it,
or the destination is an extreme location. -/
theorem stop_inv (aw zw w q n : Nat) (ql : zw ≤ q) (qh : q < zw + w)
    (root : Unbroken aw zw w 0 n) (lo hi p : Nat) (h : Run aw w q n lo hi)
    (stop : Stop aw w q p) :
    ((aw < p ∧ p < zw + w) ∨ (zw < p ∧ p < aw + w)) ∨
    (zw ≤ lo ∧ lo < zw + w) ∨ (zw < hi ∧ hi ≤ zw + w) := by
  have inv := run_inv aw zw w q n ql qh root lo hi h
  unfold Unbroken Extreme Stop at *
  omega

/-! ### Locations -/

theorem loc_of_block (x w m : Nat) (a : x * w ≤ m) (b : m < x * w + w) : m / w = x :=
  Nat.div_eq_of_lt_le a (by rw [Nat.succ_mul]; exact b)

theorem between (A z w p : Nat) (hw : 0 < w) (a : A * w < p) (b : p < z * w + w) :
    A ≤ p / w ∧ p / w ≤ z := by
  have e := Nat.div_add_mod p w
  have m := Nat.mod_lt p hw
  rw [Nat.mul_comm] at e
  constructor
  · have : A * w < (p / w + 1) * w := by rw [Nat.succ_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  · have : p / w * w < (z + 1) * w := by rw [Nat.succ_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega

theorem same_block (D x c y : Nat) (e : x / D = y / D) (a : x ≤ c) (b : c ≤ y) :
    c / D = x / D := by
  have l := Nat.div_le_div_right (c := D) a
  have r := Nat.div_le_div_right (c := D) b
  omega

/-- The decoder has at most three choices for the destination. -/
theorem three_choices (A z b w q n lo hi p : Nat) (hw : 0 < w)
    (sib : A / 2 ^ (b + 1) = z / 2 ^ (b + 1))
    (ql : z * w ≤ q) (qh : q < z * w + w)
    (root : Unbroken (A * w) (z * w) w 0 n)
    (run : Run (A * w) w q n lo hi) (stop : Stop (A * w) w q p)
    (charged : (A * w < p ∧ p < z * w + w) ∨ (z * w < p ∧ p < A * w + w) →
      A / 2 ^ b ≠ p / w / 2 ^ b) :
    (p / w / 2 ^ (b + 1) = A / 2 ^ (b + 1) ∧ A / 2 ^ b ≠ p / w / 2 ^ b) ∨
    lo / w = z ∨ (hi - 1) / w = z := by
  rcases stop_inv (A * w) (z * w) w q n ql qh root lo hi p run stop with br | ex | ex
  · refine Or.inl ⟨?_, charged br⟩
    rcases br with ⟨a, c⟩ | ⟨a, c⟩
    · obtain ⟨l, r⟩ := between A z w p hw a c
      exact same_block _ A _ z sib l r
    · obtain ⟨l, r⟩ := between z A w p hw a c
      rw [sib]
      exact same_block _ z _ A sib.symm l r
  · exact Or.inr (Or.inl (loc_of_block z w lo ex.1 ex.2))
  · exact Or.inr (Or.inr (loc_of_block z w (hi - 1) (by omega) (by omega)))

/-! ### The scale is determined -/

theorem coarser (x y i j : Nat) (e : x / 2 ^ (i + 1) = y / 2 ^ (i + 1)) (h : i < j) :
    x / 2 ^ j = y / 2 ^ j := by
  obtain ⟨r, rfl⟩ : ∃ r, j = i + 1 + r := ⟨j - (i + 1), by omega⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]

/-- `A` and `c` are siblings at one scale only, so the first choice of
the decoder is computable from `A` and `c`. -/
theorem scale_unique (A c i j : Nat)
    (hi : c / 2 ^ (i + 1) = A / 2 ^ (i + 1)) (ni : A / 2 ^ i ≠ c / 2 ^ i)
    (hj : c / 2 ^ (j + 1) = A / 2 ^ (j + 1)) (nj : A / 2 ^ j ≠ c / 2 ^ j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (coarser c A i j hi h).symm nj
  · exact h
  · exact absurd (coarser c A j i hj h).symm ni

end LinearMatroid.CutDecoder
