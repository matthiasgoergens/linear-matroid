import LinearMatroid.CrossRelease

/-! Harris inequality and the score estimate for projected winners. -/
namespace LinearMatroid.ReleaseTail
open Classical
noncomputable section
variable {α : Type}

def avg (p a b : Rat) := (1-p)*a+p*b

def mean (p : Rat) (f : Mask α → Rat) : List α → Mask α → Rat
  | [], S => f S
  | i :: rows, S => avg p (mean p f rows S) (mean p f rows (add i S))

def inc (f : Mask α → Rat) := ∀ S T, Sub S T → f S ≤ f T
def dec (f : Mask α → Rat) := ∀ S T, Sub S T → f T ≤ f S

variable {p : Rat} {f g : Mask α → Rat}

theorem avgLe (lo : 0 ≤ p) (hi : p ≤ 1) {a b c d : Rat}
    (ac : a ≤ c) (bd : b ≤ d) : avg p a b ≤ avg p c d := by
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ c-a by grind)
  have := Rat.mul_nonneg lo (show 0 ≤ d-b by grind)
  unfold avg
  grind

theorem opposite {a b c d : Rat} (lo : 0 ≤ p) (hi : p ≤ 1)
    (ab : a ≤ b) (dc : d ≤ c) :
    avg p (a*c) (b*d) ≤ avg p a b * avg p c d := by
  have := Rat.mul_nonneg (Rat.mul_nonneg lo (show 0 ≤ 1-p by grind))
    (Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ c-d by grind))
  unfold avg
  grind

theorem harris (lo : 0 ≤ p) (hi : p ≤ 1) (rows : List α) (S : Mask α)
    (up : inc f) (down : dec g) :
    mean p (fun T => f T * g T) rows S ≤
      mean p f rows S * mean p g rows S := by
  have mon (l : List α) (U V : Mask α) (h : Sub U V) :
      mean p f l U ≤ mean p f l V ∧ mean p g l V ≤ mean p g l U := by
    induction l generalizing U V with
    | nil => exact ⟨up U V h,down U V h⟩
    | cons i l ih =>
      obtain ⟨a,b⟩ := ih U V h
      obtain ⟨c,d⟩ := ih (add i U) (add i V) (by unfold Sub add at *; grind)
      exact ⟨avgLe lo hi a c,avgLe lo hi b d⟩
  induction rows generalizing S with
  | nil => exact Rat.le_refl
  | cons i rows ih =>
    obtain ⟨u,v⟩ := mon rows S (add i S) (fun x h => .inr h)
    exact Rat.le_trans (avgLe lo hi (ih S) (ih (add i S))) (opposite lo hi u v)

theorem linear (p : Rat) (f g : Mask α → Rat) (rows : List α) (S : Mask α) :
    mean p (fun T => f T + g T) rows S =
      mean p f rows S + mean p g rows S := by
  induction rows generalizing S with
  | nil => rfl
  | cons i rows ih => simp only [mean,ih,avg]; grind

theorem combine {a b c d e k : Rat} (h : e ≤ b*c) (u : d ≤ k*c+e) :
    (a+b)*c-d ≥ (a-k)*c := by grind

/-- Y counts marked winners, Z all other winners. The left side is
minus p(1-p) times the probability derivative when Y+Z counts releases. -/
theorem score (lo : 0 ≤ p) (hi : p ≤ 1) (rows : List α) (S : Mask α)
    (Y Z : Mask α → Rat) (k : Rat) (up : inc Y) (other : inc Z) :
    let A := fun T => if Y T ≤ k then (1:Rat) else 0
    let N := fun T => Y T + Z T
    mean p N rows S * mean p A rows S - mean p (fun T => N T * A T) rows S ≥
      (mean p Y rows S - k) * mean p A rows S := by
  intro A N
  have down : dec A := by
    intro U V h; have := up U V h
    unfold A; split <;> split <;> grind
  have a := harris lo hi rows S other down
  have b : mean p (fun T => N T * A T) rows S ≤
      k * mean p A rows S + mean p (fun T => Z T * A T) rows S := by
    clear a
    induction rows generalizing S with
    | nil => simp only [mean,N,A]; split <;> grind
    | cons i rows ih =>
      have := avgLe lo hi (ih S) (ih (add i S))
      simp only [mean,avg] at *
      grind
  have c : mean p N rows S = mean p Y rows S + mean p Z rows S :=
    linear p Y Z rows S
  rw [c]
  exact combine a b

/-- A random interval would bias the lower-tail test. This fixed window
depends only on a preselected reference length and the step number. -/
theorem window {l r t i s h : Nat} (width : r = l+s) (cut : h = s/4)
    (bad : r-h < t) (inside : t ≤ r) (big : 16 ≤ s) :
    2*h ≤ t ∧ 3*s ≤ 16*h ∧
      (t-2*h < i → i ≤ t-h → l+h < i ∧ i ≤ r-h) := by omega

theorem margin {s h u β : Rat} (big : 3*s ≤ 16*h)
    (few : 32*u ≤ β*s) (lo : 0 ≤ β) (hi : β ≤ 1) (pos : 0 ≤ u) :
    5*β*s ≤ 32*β*(h-u) := by
  have := Rat.mul_nonneg lo (show 0 ≤ 16*h-3*s by grind)
  have := Rat.mul_nonneg pos (show 0 ≤ 1-β by grind)
  grind

end
end LinearMatroid.ReleaseTail
