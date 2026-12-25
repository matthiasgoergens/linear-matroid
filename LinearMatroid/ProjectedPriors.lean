import Std

namespace LinearMatroid.ProjectedPriors

variable {α β : Type}

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem add (xs : List α) (f g : α → Nat) :
    mass xs (fun i => f i + g i) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    omega

/-- For a fixed input, each arrow may be covered by different masks.
The list of masks can use repetitions to represent rational probabilities. -/
theorem coverage (edges : List α) (masks : List β) (weight : α → Nat)
    (hit : α → β → Bool) (h : Nat)
    (cover : ∀ e ∈ edges, masks.length ≤ h * mass masks
      (fun b => if hit e b then 1 else 0)) :
    masks.length * mass edges weight ≤ h * mass masks
      (fun b => mass edges (fun e => if hit e b then weight e else 0)) := by
  induction edges with
  | nil => simp [mass]
  | cons a xs ih =>
    have step := Nat.mul_le_mul_right (weight a) (cover a (by simp))
    have scale : mass masks (fun b => if hit a b then 1 else 0) * weight a =
        mass masks (fun b => if hit a b then weight a else 0) := by
      clear step ih cover
      induction masks with
      | nil => simp [mass]
      | cons b bs hyp =>
        simp only [mass, List.map_cons, List.sum_cons, Nat.add_mul] at *
        rw [hyp]
        cases hit a b <;> simp
    rw [Nat.mul_assoc, scale] at step
    have sum := Nat.add_le_add step (ih (fun e he => cover e (by simp [he])))
    rw [← Nat.mul_add, ← Nat.mul_add, ← add] at sum
    exact sum

/-- X = h times exceptional weight, Y = h times retained weight,
Z = h times message length, D = h times divergence, P covers initial
work and scaled additive message costs. -/
theorem absorb (A C X Y Z D P : Nat)
    (bill : A ≤ P + 1024*C)
    (kept : C ≤ 3*(4*Y + X))
    (bits : 2^24 * Z ≤ 2^24 * P + 18*A)
    (information : Y ≤ 2*(D + Z)) :
    A ≤ 2^16 * (P + D + X) := by omega

end LinearMatroid.ProjectedPriors
