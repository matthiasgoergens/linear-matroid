import LinearMatroid.Posterior
import LinearMatroid.PoolCredit

/-! Intersections of nearly tight sets and the reciprocal sampling menu. -/
namespace LinearMatroid.CoreThinning
open Classical Freeze
noncomputable section
variable {α : Type}

def meet (A B : Mask α) : Mask α := fun i => A i ∧ B i

theorem cross (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (A B : Mask α) (dense : sizeOfMask (join A B) xs ≤ 2*M.r (join A B)) :
    2*M.r (meet A B) + sizeOfMask A xs + sizeOfMask B xs ≤
    2*M.r A + 2*M.r B + sizeOfMask (meet A B) xs := by
  have sub := Posterior.rankSubmod M xs full A B
  have counts (ys : List α) :
      sizeOfMask (join A B) ys + sizeOfMask (meet A B) ys =
      sizeOfMask A ys + sizeOfMask B ys := by
    unfold sizeOfMask join meet
    induction ys with
    | nil => simp [tally]
    | cons i ys ih =>
      by_cases a : A i <;> by_cases b : B i <;>
        simp [tally,a,b] at ih ⊢ <;> omega
  have := counts xs
  unfold meet at *
  omega

def common (l : List (Mask α)) : Mask α := fun i => ∀ A ∈ l, A i

theorem intersection (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (dense : ∀ A, sizeOfMask A xs ≤ 2*M.r A)
    (l : List (Mask α)) (ne : l ≠ []) :
    2*M.r (common l) ≤ sizeOfMask (common l) xs +
      (l.map (fun A => 2*M.r A - sizeOfMask A xs)).sum := by
  induction l with
  | nil => contradiction
  | cons A l ih =>
    by_cases e : l = []
    · subst l
      rw [show common [A] = A by funext i; simp [common]]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    have := ih e
    have := cross M xs full A (common l) (dense _)
    rw [show common (A::l) = meet A (common l) by funext i; simp [meet,common]]
    simp only [List.map_cons,List.sum_cons]
    omega

/-- All elements already spanned by the old sample contribute nullity
when added together. -/
theorem spanned (M : Rank α) (A : Mask α) (l : List α)
    (h : ∀ i ∈ l, M.r (add i A) ≤ M.r A) :
    M.r (fun i => A i ∨ i ∈ l) = M.r A := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let B : Mask α := fun j => A j ∨ j ∈ l
    have eq : M.r B = M.r A := ih (by grind)
    have := M.diminish i A B (fun _ => Or.inl)
    have := M.step i B
    have := h i (by simp)
    rw [show (fun j => A j ∨ j ∈ i::l) = add i B by
      funext j; simp only [add,B,List.mem_cons]; grind]
    omega

/-- At rate 1/j the ordinary gain is j times expected nullity
minus expected cyclic size. Increasing the rate to 1/(j-1)
adds at least 1/(j-1) times the cyclic size in expectation. -/
theorem reciprocal (j v prev cyclic gain : Rat) (hj : 2 ≤ j)
    (pos : 0 ≤ v) (law : gain = j*v-cyclic)
    (grow : cyclic ≤ (j-1)*(prev-v)) :
    2*v ≤ prev + max 0 gain := by
  have h : 0 ≤ (j-1)*(prev+max 0 gain-2*v) := by
    have := Rat.mul_nonneg (show 0 ≤ j-2 by grind) (show 0 ≤ max 0 gain by grind)
    grind
  by_cases e : 2*v ≤ prev + max 0 gain
  · exact e
  have := Rat.mul_pos (show 0 < j-1 by grind) (show 0 < 2*v-(prev+max 0 gain) by grind)
  grind

def twice : Nat → Rat
  | 0 => 1
  | k+1 => 2*twice k

theorem iterate (v : Nat → Rat) (g : Rat) (upper : 0 ≤ g)
    (step : ∀ i, 2*v (i+1) ≤ v i+g) (k : Nat) :
    twice k * (v k-g) ≤ v 0 := by
  induction k with
  | zero => simp [twice]; grind
  | succ k ih =>
    have pos : 0 ≤ twice k := by
      clear ih
      induction k with
      | zero => simp [twice]; grind
      | succ k h => rw [twice]; grind
    have := Rat.mul_le_mul_of_nonneg_left (step k) pos
    rw [twice]
    grind

theorem sixteenth (slack cover v g : Rat)
    (near : 65536*slack ≤ 1) (mass : 1 ≤ 4096*cover)
    (overlap : cover ≤ 2*v+4*slack)
    (bound : twice 15 * (v-g) ≤ 1) :
    1 ≤ 16384*g := by
  have a : twice 15 = 32768 := by simp [twice]; grind
  rw [a] at bound
  grind

end
end LinearMatroid.CoreThinning
