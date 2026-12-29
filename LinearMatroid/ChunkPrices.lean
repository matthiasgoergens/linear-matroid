import LinearMatroid.StarGaps

namespace LinearMatroid.ChunkPrices

/-- Pay one separator per chain per chunk. -/
theorem separators {w t c m : Nat} (wt : w ≤ t) (wm : w ≤ m)
    (pack : t*c ≤ t + 2*m) : w*c ≤ 3*m := by
  cases c with
  | zero => simp
  | succ c =>
    have := Nat.mul_le_mul_right c wt
    rw [Nat.mul_succ] at pack ⊢
    omega

/-- Chunk indices start at zero. The previous boundary is cut j. -/
def price (cut : Nat → Nat) (j : Nat) (single : Bool) :=
  if single then cut (j+1) else cut j

theorem before {cut : Nat → Nat} {j trigger y : Nat} {single : Bool}
    (early : cut j ≤ trigger) (last : single = true → cut (j+1) = trigger)
    (lt : trigger < y) : price cut j single < y := by
  unfold price
  split <;> grind

theorem crossing {cut : Nat → Nat} {i j b y : Nat} {single : Bool}
    (mono : ∀ u v, u ≤ v → cut u ≤ cut v) (ij : i ≤ j)
    (win : b ≤ cut (i+1)) (lose : price cut j single < y) :
    (b ≤ cut (i+1) ∧ cut (i+1) ≤ price cut j single ∧ price cut j single < y)
      ∨ (i = j ∧ single = false) := by
  by_cases h : i = j ∧ single = false
  · exact .inr h
  refine .inl ⟨win, ?_, lose⟩
  unfold price
  split <;> apply mono <;> grind

theorem twoGroups {a b c own last : Nat}
    (ha : a = own ∨ a = last) (hb : b = own ∨ b = last)
    (hc : c = own ∨ c = last) : a = b ∨ b = c ∨ a = c := by grind

/-- Large lists cost few discarded rows. Each retained nominee occurs
at most twice and each false positive costs one suspension. -/
theorem roundBound {m rank z lost retained unionSize errors : Nat}
    (active : m ≤ 192*rank) (cover : 1048576*z ≤ m)
    (volume : 1536*lost ≤ 2*m) (rows : rank ≤ retained + lost + z)
    (copies : retained ≤ 2*unionSize) (wrong : errors ≤ z) :
    m ≤ 768*unionSize ∧ 192*errors ≤ unionSize := by omega

theorem accumulate {m w e later : Nat} (step : 192*e ≤ w)
    (sub : w ≤ m) (tail : 192*later ≤ m-w) : 192*(e+later) ≤ m := by omega

end LinearMatroid.ChunkPrices
