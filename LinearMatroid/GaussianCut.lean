import LinearMatroid.MaskRefine

/-! Finite part of Gaussian comparison. Calculus is external. -/
namespace LinearMatroid.GaussianCut
open Freeze MaskLayers
variable {α : Type}

def score (r : Mask α → Nat) (u : α → Nat) (m : Nat) :=
  total (fun j => r (fun x => j ≤ u x)) m

theorem lattice (r : Mask α → Nat) (sub : Submod r) (u v : α → Nat) (m : Nat) :
    score r (fun x => max (u x) (v x)) m + score r (fun x => min (u x) (v x)) m ≤
      score r u m + score r v m := by
  induction m with
  | zero => simp [score,total]
  | succ m ih =>
    have h := sub (fun x => m+1 ≤ u x) (fun x => m+1 ≤ v x)
    have a : (fun x => m+1 ≤ max (u x) (v x)) =
        join (fun x => m+1 ≤ u x) (fun x => m+1 ≤ v x) := by
      funext x; apply propext; unfold join; omega
    have b : (fun x => m+1 ≤ min (u x) (v x)) =
        meet (fun x => m+1 ≤ u x) (fun x => m+1 ≤ v x) := by
      funext x; apply propext; unfold meet; omega
    simp only [score,total,a,b] at ih ⊢
    omega

def sm (xs : List α) (f : α → Rat) := (xs.map f).sum

theorem sm_add (xs : List α) (f g : α → Rat) :
    sm xs (fun x => f x + g x) = sm xs f + sm xs g := by
  induction xs with
  | nil => simp [sm] <;> grind
  | cons x xs ih => simp only [sm,List.map_cons,List.sum_cons] at *; grind

theorem sm_zero (xs : List α) : sm xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [sm] <;> grind

theorem swap (xs ys : List α) (f : α → α → Rat) :
    sm xs (fun i => sm ys (f i)) = sm ys (fun j => sm xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sm_zero ys).symm
  | cons x xs ih =>
    change sm ys (f x) + sm xs (fun i => sm ys (f i)) =
      sm ys (fun j => f x j + sm xs (fun i => f i j))
    rw [sm_add,ih]

theorem sm_pos (xs : List α) (f : α → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sm xs f := by
  induction xs with
  | nil => simp [sm] <;> grind
  | cons x xs ih =>
    have := h x
    simp only [sm,List.map_cons,List.sum_cons] at *
    grind

/-- Subtract a constant in each row of the Hessian. -/
theorem center (xs : List α) (h c : α → Rat) (a : Rat) (zero : sm xs h = 0) :
    sm xs (fun j => h j * (c j - a)) = sm xs (fun j => h j * c j) := by
  suffices ∀ ys, sm ys (fun j => h j * (c j - a)) =
      sm ys (fun j => h j * c j) - sm ys h * a by
    rw [this,zero]; grind
  intro ys
  induction ys with
  | nil => simp [sm] <;> grind
  | cons j ys ih => simp only [sm,List.map_cons,List.sum_cons] at *; grind

/-- The trace pairing is nonnegative for an increment variance increase.
c denotes the difference of two covariance matrices. -/
theorem compare (xs : List α) (h c : α → α → Rat)
    (sym : ∀ i j, h i j = h j i) (zero : ∀ i, sm xs (h i) = 0)
    (off : ∀ i j, i ≠ j → h i j ≤ 0)
    (inc : ∀ i j, 0 ≤ c i i + c j j - c i j - c j i) :
    0 ≤ sm xs (fun i => sm xs (fun j => h i j * c i j)) := by
  let f := fun i j => h i j * (c i j - c i i)
  have pair (i j : α) : 0 ≤ f i j + f j i := by
    by_cases e : i = j
    · subst j; unfold f; grind
    have := Rat.mul_nonneg (show 0 ≤ -h i j by have := off i j e; grind) (inc i j)
    unfold f
    rw [←sym i j]
    grind
  have p := sm_pos xs (fun i => sm xs (fun j => f i j + f j i))
    (fun i => sm_pos xs _ (pair i))
  simp only [sm_add] at p
  rw [←swap xs xs f] at p
  have eq (i : α) : sm xs (f i) = sm xs (fun j => h i j * c i j) :=
    center xs (h i) (c i) _ (zero i)
  have a := congrArg (sm xs) (funext eq)
  grind

end LinearMatroid.GaussianCut
