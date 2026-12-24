import LinearMatroid.MaskLayers

/-! Refining a layer at a random bit, and charging cross-cell mass. -/
namespace LinearMatroid.MaskRefine
open Freeze MaskLayers Classical
noncomputable section
variable {α : Type}

/-- Sum of the two ranks after putting A first, for one remaining mask.
The first child is a restriction, the second a contraction. -/
def splitRank (r : Mask α → Nat) (A B : Mask α) :=
  r (meet A B) + (r (join A B) - r A)

theorem rankBudget (r : Mask α → Nat) (sub : Submod r)
    (mon : ∀ X Y, Sub X Y → r X ≤ r Y) (A : Mask α) (bits : List (Mask α)) :
    (bits.map (splitRank r A)).sum ≤ load r bits := by
  induction bits with
  | nil => exact Nat.le_refl _
  | cons B t ih =>
    have := mon A (join A B) (fun _ e => .inl e)
    have := sub A B
    simp only [load,List.map_cons,List.sum_cons,splitRank] at *
    omega

/-- Every label has j+1 ones. Inside A, removing the split bit
leaves j ones, and outside it leaves j+1. -/
theorem refine (r : Mask α → Nat) (sub : Submod r)
    (mon : ∀ X Y, Sub X Y → r X ≤ r Y) (A : Mask α) (bits : List (Mask α))
    (j : Nat) :
    (bits.map (splitRank r A)).sum + (j+1)*r (fun _ => True) ≤
      load r (A::bits) + j*r A + (j+1)*(r (fun _ => True) - r A) := by
  have := rankBudget r sub mon A bits
  have b := mon A (fun _ => True) (fun _ _ => trivial)
  have e := Nat.mul_sub (j+1) (r (fun _ => True)) (r A)
  have := Nat.mul_le_mul_left (j+1) b
  change _ ≤ r A + load r bits + _ + _
  rw [e,Nat.succ_mul j (r A)] at *
  omega

/-- If the sum of all first-move distances is S, and conditional
subtrees each cost at most a/b times their remaining budget, then
the ratio increases by at most 1/m. All inputs may be scaled. -/
theorem average (S m a b : Nat) (moves tails : List Nat)
    (cover : moves.sum ≤ S) (children : b*tails.sum ≤ m*(a*S)) :
    b*(moves.sum + tails.sum) ≤ (b+m*a)*S := by
  have := Nat.mul_le_mul_left b cover
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc m]
  omega

/-- In a three-cell partition the six orders put each cell last
twice. A candidate added from that cell cannot appear in those two. -/
theorem three (a b c : Nat) :
    (a+b)+(a+b)+(a+c)+(a+c)+(b+c)+(b+c) = 4*(a+b+c) := by omega

def mass (xs : List α) (w : α → Rat) : Rat := (xs.map w).sum

theorem swap {β : Type} (xs : List α) (ys : List β) (w : α → β → Rat) :
    mass xs (fun x => mass ys (w x)) = mass ys (fun y => mass xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    simp only [mass,List.map_nil,List.sum_nil]
    induction ys <;> simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons] <;> grind
  | cons x t ih =>
    change mass ys (w x) + mass t _ = _
    rw [ih]
    clear ih
    induction ys with
    | nil => simp [mass]; grind
    | cons y s ih =>
      simp only [mass,List.map_cons,List.sum_cons] at *
      grind

theorem mono (xs : List α) (f g : α → Rat) (h : ∀ x, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    have := h x; grind

def cross (A : Mask α) (x y : α) := A x ∧ ¬ A y

theorem sep (bits : List (Mask α)) (x y : α) (w : Rat) (nn : 0 ≤ w)
    (diff : w ≠ 0 → ∃ A ∈ bits, cross A x y) :
    w ≤ mass bits (fun A => if cross A x y then w else 0) := by
  have pos (bs : List (Mask α)) :
      0 ≤ mass bs (fun A => if cross A x y then w else 0) := by
    induction bs with
    | nil => exact Rat.le_refl
    | cons A bs ih =>
      simp only [mass,List.map_cons,List.sum_cons] at *
      split <;> grind
  by_cases z : w = 0
  · have := pos bits; grind
  obtain ⟨A,m,d⟩ := diff z
  induction bits with
  | nil => contradiction
  | cons B bs ih =>
    have := pos bs
    simp only [mass,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp m with e|m
    · subst B; grind
    · have := ih (fun _ => ⟨A,m,d⟩) m
      split <;> grind

/-- Directed mass between different signatures of equal weight
is paid by the sum of the mask cuts. -/
theorem transport (bits : List (Mask α)) (xs : List α) (w : α → α → Rat)
    (nn : ∀ x y, 0 ≤ w x y)
    (diff : ∀ x y, w x y ≠ 0 → ∃ A ∈ bits, cross A x y)
    (bill : Mask α → Rat)
    (cap : ∀ A, mass xs (fun x => mass xs (fun y =>
      if cross A x y then w x y else 0)) ≤ bill A) :
    mass xs (fun x => mass xs (w x)) ≤ mass bits bill := by
  refine Rat.le_trans ?_ (mono bits _ _ cap)
  rw [swap bits xs]
  apply mono
  intro x
  rw [swap bits xs]
  exact mono xs _ _ (fun y => sep bits x y _ (nn x y) (diff x y))

end
end LinearMatroid.MaskRefine
