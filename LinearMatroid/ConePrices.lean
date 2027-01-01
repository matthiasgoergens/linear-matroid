import LinearMatroid.MaskTransport

/-! Finite algebra of the cube cone bound. The integration of the
differential inequality is a written argument. -/
namespace LinearMatroid.ConePrices
open GaussianCut MaskTransport
variable {α ι : Type}

private theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have a : 0 ≤ -x := by grind
  have := Rat.mul_nonneg a a
  grind

def count (is : List ι) := sm is (fun _ => 1)

theorem variance (is : List ι) (d : ι → Rat) (a : Rat) :
    0 ≤ sm is (fun i => d i*d i) - 2*a*sm is d + count is*a*a := by
  induction is with
  | nil => simp [count,sm] <;> grind
  | cons i l ih =>
    have := square (d i-a)
    simp only [count,sm,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem cauchy (is : List ι) (d : ι → Rat) :
    sm is d * sm is d ≤ count is * sm is (fun i => d i*d i) := by
  induction is with
  | nil => simp [count,sm]
  | cons i l ih =>
    have b := variance l d (d i)
    simp only [count,sm,List.map_cons,List.sum_cons] at b ih ⊢
    grind

theorem speed (is : List ι) (d : ι → Rat) (c t : Rat)
    (factor : count is ≤ c*c) (lo : -sm is d ≤ t) (hi : t ≤ sm is d) :
    t*t ≤ c*c * sm is (fun i => d i*d i) := by
  have s := Rat.mul_nonneg (show 0 ≤ sm is d-t by grind) (show 0 ≤ sm is d+t by grind)
  have p := sm_pos is (fun i => d i*d i) (fun _ => square _)
  have := Rat.mul_nonneg (show 0 ≤ c*c-count is by grind) p
  have := cauchy is d
  grind

def gram (is : List ι) (u : α → ι → Rat) (c : Rat) (v : α → Rat) (x y : α) :=
  c*c * sm is (fun i => u x i*u y i) - v x*v y

/-- The Hessian pairing of the spatial Laplacian minus the time
derivative of order two is nonnegative. d is the absolute difference. -/
theorem wave (xs : List α) (is : List ι) (u : α → ι → Rat) (c : Rat)
    (v : α → Rat) (h : α → α → Rat) (d : α → α → ι → Rat)
    (sym : ∀ i j, h i j = h j i) (zero : ∀ i, sm xs (h i) = 0)
    (off : ∀ i j, i ≠ j → h i j ≤ 0)
    (factor : count is ≤ c*c)
    (sq : ∀ x y i, d x y i * d x y i = (u x i-u y i)*(u x i-u y i))
    (lip : ∀ x y, -sm is (d x y) ≤ v x-v y ∧ v x-v y ≤ sm is (d x y)) :
    0 ≤ sm xs (fun x => sm xs (fun y => h x y * gram is u c v x y)) := by
  apply compare xs h (gram is u c v) sym zero off
  intro x y
  have s := speed is (d x y) c (v x-v y) factor (lip x y).1 (lip x y).2
  have eq (l : List ι) :
      sm l (fun i => d x y i*d x y i) =
        sm l (fun i => u x i*u x i) + sm l (fun i => u y i*u y i) -
        sm l (fun i => u x i*u y i) - sm l (fun i => u y i*u x i) := by
    induction l with
    | nil => simp [sm] <;> grind
    | cons i l ih =>
      have := sq x y i
      simp only [sm,List.map_cons,List.sum_cons] at ih ⊢
      grind
  rw [eq] at s
  unfold gram
  grind

/-- The spatial cross-section has a plateau [-q,q] inside [-r,r].
The derivative jumps of one affine hinge are charged by its tent height. -/
def plus (x : Rat) := max 0 x

theorem plateau (q r z : Rat) (pos : 0 ≤ q) (le : q ≤ r) :
    plus (r-z) + plus (-r-z) - plus (q-z) - plus (-q-z) =
      plus (r - max q (max z (-z))) := by
  unfold plus
  grind

/-- The same outer-face integral occurs on both sides of the wave
inequality. The initial displacement is nonpositive. The ridge means
are normalised to equal mass on the positive and negative halves. -/
theorem cancel (outer initial pos neg val cost k : Rat)
    (init : initial ≤ 0)
    (flux : outer - 2*initial ≤ outer - (pos+neg))
    (test : val - k*cost ≤ pos+neg) : val ≤ k*cost := by
  grind

theorem assign (ps : List (α × α)) (ys : List α) (ne : ys ≠ [])
    (d : α → α → Rat) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (u v : α → Rat)
    (dual : ∀ p ∈ ps, p.2 ∈ ys ∧ (∀ z ∈ ys, u p.1 + v z ≤ d p.1 z) ∧
      u p.1 + v p.2 = d p.1 p.2)
    (outer initial pos neg : (α → Rat) → Rat) (budget k : Rat)
    (cert : ∀ f : α → Rat, (∀ x y, f x - f y ≤ d x y) →
      initial f ≤ 0 ∧ outer f - 2*initial f ≤ outer f - (pos f + neg f) ∧
      cost ps (fun x y => f x-f y) - k*budget ≤ pos f+neg f) :
    cost ps d ≤ k*budget := by
  apply transport ps ys ne d diag tri u v dual
  intro f lip
  obtain ⟨a,b,e⟩ := cert f lip
  exact cancel _ _ _ _ _ _ _ a b e

end LinearMatroid.ConePrices
