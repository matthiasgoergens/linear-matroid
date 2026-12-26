import LinearMatroid.DotLayers

/-! Dot defects of a contraction versus the original rank table.

For a rank function `r` and a set `C` put `g(S) = r(S ∪ C) - r(S)`; this is
`DotLayers.gap M C S`. The contraction rank is `r_C(S) = r(S ∪ C) - r(C)`, so
`r_C = r + g - r(C)` and every dot defect of `r_C` is the dot defect of `r`
plus the mixed difference of `g`. For a single contracted element `g` is a
non-increasing 0/1 function, which pins the mixed difference to one of two
patterns.

Sets are masks, `join` is union and `add` inserts one element, as in
`DotCells`/`DotLayers`. Monotonicity of `r` and of `g` is derived from the
single-element `Rank` axioms through `HiddenHierarchy.mono` and
`DotLayers.anti`, which need an enumeration `xs` of the ground type. -/
namespace LinearMatroid.DotDifference
open Classical Freeze HiddenHierarchy DotLayers
variable {α : Type}

/-- Dot defect of an integer set function on the cell `S, S+x, S+y, S+x+y`. -/
def defect (f : Mask α → Int) (S : Mask α) (x y : α) : Int :=
  f (add x S) + f (add y S) - f S - f (add x (add y S))

/-- The rank table as an integer function. -/
def rk (M : Rank α) (S : Mask α) : Int := M.r S

/-- Contraction rank `r(S ∪ C) - r(C)`. -/
def con (M : Rank α) (C S : Mask α) : Int := (M.r (join S C) : Int) - M.r C

/-- `g(S) = r(S ∪ C) - r(S)` as an integer function. -/
def gp (M : Rank α) (C S : Mask α) : Int := (gap M C S : Nat)

/-- The four values of `g` on a cell. -/
def pattern (M : Rank α) (C S : Mask α) (x y : α) (a b c d : Nat) :=
  gap M C S = a ∧ gap M C (add x S) = b ∧ gap M C (add y S) = c ∧
    gap M C (add x (add y S)) = d

/-! ### (A) `g` is non-increasing -/

/-- Restatement of `DotLayers.anti`: submodularity of the rank. -/
theorem gapAnti (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (C : Mask α) {S T : Mask α} (st : Sub S T) : gap M C T ≤ gap M C S :=
  anti (M := M) xs full C st

/-- The truncated subtraction in `gap` is exact. -/
theorem gapExact (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs) (C S : Mask α) :
    gp M C S = (M.r (join S C) : Int) - M.r S := by
  have := mono M xs full (A := S) (B := join S C) (fun _ => Or.inl)
  unfold gp gap
  omega

/-- `r_C = r + g - r(C)`. -/
theorem conSplit (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs) (C S : Mask α) :
    con M C S = rk M S + gp M C S - M.r C := by
  have := gapExact M xs full C S
  unfold con rk
  omega

/-! ### (B) the linear identity -/

/-- Dot in the contraction minus dot in the original table is the mixed
difference of `g`. -/
theorem defectSplit (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (C S : Mask α) (x y : α) :
    defect (con M C) S x y - defect (rk M) S x y = defect (gp M C) S x y := by
  have := conSplit M xs full C S
  have := conSplit M xs full C (add x S)
  have := conSplit M xs full C (add y S)
  have := conSplit M xs full C (add x (add y S))
  unfold defect
  omega

/-- Two contractions compared: the constants `r(Cᵢ)` and the common table cancel. -/
theorem defectTwo (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (C₁ C₂ S : Mask α) (x y : α) :
    defect (con M C₁) S x y - defect (con M C₂) S x y =
      defect (gp M C₁) S x y - defect (gp M C₂) S x y := by
  have := defectSplit M xs full C₁ S x y
  have := defectSplit M xs full C₂ S x y
  omega

/-- Contracting nothing gives `g = 0`. -/
theorem gapEmpty (M : Rank α) (S : Mask α) : gap M (fun _ => False) S = 0 := by
  unfold gap
  rw [show join S (fun _ => False) = S by funext t; simp [join]]
  omega

theorem defectEmpty (M : Rank α) (S : Mask α) (x y : α) :
    defect (gp M (fun _ => False)) S x y = 0 := by
  simp only [defect, gp, gapEmpty]
  omega

/-! ### (C) the 0/1 classification -/

/-- A non-increasing 0/1 function on a cell takes one of six patterns. -/
theorem sixPatterns {a b c d : Nat} (one : a ≤ 1) (ba : b ≤ a) (ca : c ≤ a)
    (db : d ≤ b) (dc : d ≤ c) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  omega

/-- The mixed difference `b + c - a - d` of such a function is `1` exactly on
`(1,1,1,0)`, `-1` exactly on `(1,0,0,0)`, and `0` otherwise. -/
theorem classify {a b c d : Nat} (one : a ≤ 1) (ba : b ≤ a) (ca : c ≤ a)
    (db : d ≤ b) (dc : d ≤ c) (D : Int) (eq : D = (b : Int) + c - a - d) :
    (D = -1 ∨ D = 0 ∨ D = 1) ∧
    (D = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∧
    (D = -1 ↔ a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
    (D = 0 ↔ ¬(a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∧ ¬(a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0)) := by
  omega

/-- Contracting one element: `g ≤ 1`. -/
theorem gapUnit (M : Rank α) (b₀ : α) (S : Mask α) :
    gap M (fun t => t = b₀) S ≤ 1 := by
  have := M.step b₀ S
  unfold gap
  rw [show join S (fun t => t = b₀) = add b₀ S by
    funext t; simp [join, add, or_comm]]
  omega

/-- The classification for `g` built from a single element `b₀`. -/
theorem classifyGap (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (b₀ : α) (S : Mask α) (x y : α) :
    let C : Mask α := fun t => t = b₀
    let D := defect (gp M C) S x y
    (D = -1 ∨ D = 0 ∨ D = 1) ∧
    (D = 1 ↔ pattern M C S x y 1 1 1 0) ∧
    (D = -1 ↔ pattern M C S x y 1 0 0 0) ∧
    (D = 0 ↔ ¬ pattern M C S x y 1 1 1 0 ∧ ¬ pattern M C S x y 1 0 0 0) := by
  intro C D
  have one := gapUnit M b₀ S
  have ba := gapAnti M xs full C (S := S) (T := add x S) (fun _ => Or.inr)
  have ca := gapAnti M xs full C (S := S) (T := add y S) (fun _ => Or.inr)
  have db := gapAnti M xs full C (S := add x S) (T := add x (add y S))
    (fun _ h => h.imp_right Or.inr)
  have dc := gapAnti M xs full C (S := add y S) (T := add x (add y S)) (fun _ => Or.inr)
  exact classify one ba ca db dc D rfl

/-! ### (D) where the two dot tables differ -/

/-- For a single contracted element, if both defects are dot indicators then
the contraction has a dot the original lacks exactly on `(1,1,1,0)`, the
original has a dot the contraction lacks exactly on `(1,0,0,0)`, and the two
agree on every other cell. -/
theorem dotsDiffer (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (b₀ : α) (S : Mask α) (x y : α)
    (hr : defect (rk M) S x y = 0 ∨ defect (rk M) S x y = 1)
    (hc : defect (con M (fun t => t = b₀)) S x y = 0 ∨
      defect (con M (fun t => t = b₀)) S x y = 1) :
    let C : Mask α := fun t => t = b₀
    (defect (con M C) S x y = 1 ∧ defect (rk M) S x y = 0 ↔
      pattern M C S x y 1 1 1 0) ∧
    (defect (con M C) S x y = 0 ∧ defect (rk M) S x y = 1 ↔
      pattern M C S x y 1 0 0 0) ∧
    (defect (con M C) S x y ≠ defect (rk M) S x y ↔
      pattern M C S x y 1 1 1 0 ∨ pattern M C S x y 1 0 0 0) := by
  intro C
  have split := defectSplit M xs full C S x y
  obtain ⟨_, p, n, _⟩ := classifyGap M xs full b₀ S x y
  change defect (gp M C) S x y = 1 ↔ _ at p
  change defect (gp M C) S x y = -1 ↔ _ at n
  change defect (con M C) S x y = 0 ∨ defect (con M C) S x y = 1 at hc
  rw [← p, ← n]
  omega

end LinearMatroid.DotDifference
