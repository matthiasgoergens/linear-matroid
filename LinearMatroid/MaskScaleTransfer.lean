import LinearMatroid.ZeroFirst
import LinearMatroid.LayoutSlack

/-! Forecast transfer between unrelated systems of cuts. -/
namespace LinearMatroid.MaskScaleTransfer
open Classical MaskLayers ZeroFirst
noncomputable section
variable {α : Type}

def dist (xs : List α) (f g : Mask α) :=
  sizeOfMask (fun x => ¬ (f x ↔ g x)) xs

def missing (xs : List α) (f g : Mask α) :=
  sizeOfMask (fun x => f x ∧ ¬g x) xs

theorem via (xs : List α) (g a b : Mask α)
    (ha : sizeOfMask a xs = sizeOfMask g xs) (hb : sizeOfMask b xs = sizeOfMask g xs) :
    dist xs a b ≤ 2 * (missing xs g a + missing xs g b) := by
  have aux (l : List α) :
      dist l a b + 2 * sizeOfMask g l ≤
      2 * (missing l g a + missing l g b) + sizeOfMask a l + sizeOfMask b l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      simp only [dist,missing,sizeOfMask,tally] at *
      by_cases u : g x <;> by_cases v : a x <;> by_cases w : b x <;>
        simp [u,v,w] <;> omega
  have := aux xs
  omega

def gap (M : Rank α) (xs : List α) (bits : List (Mask α)) :=
  load M.r bits - load (wins M xs) bits

theorem transfer (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (g a b : Mask α) (u v : List (Mask α))
    (ha : sizeOfMask a xs = sizeOfMask g xs) (hb : sizeOfMask b xs = sizeOfMask g xs)
    (ua : missing xs g a = below (stage M xs u) (u.length+1))
    (vb : missing xs g b = below (stage M xs v) (v.length+1)) :
    dist xs a b ≤ 2 * (gap M xs u + gap M xs v) := by
  have := via xs g a b ha hb
  have hu := additive M xs full u
  have hv := additive M xs full v
  unfold gap
  omega

/-- In units clearing all denominators, V ≤ n / 4^d, and at most
4^d calls have expected error at most n / (256 * 16^d) each.
With p=1/16, the new expected volume is at most V/8+32 errors. -/
theorem nextVolume (n z v err child : Nat) (volume : z*v ≤ n)
    (errors : 256*z*err ≤ n) (square : 8*child ≤ v + 256*err) :
    (4*z)*child ≤ n := by
  have h := Nat.mul_le_mul_left z square
  rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm z 8, ← Nat.mul_assoc z 256,
      Nat.mul_comm z 256] at h
  rw [Nat.mul_assoc 8] at h
  rw [Nat.mul_assoc 4]
  omega

/-- A quadratic price in the depth is affordable. -/
theorem quadratic (d : Nat) :
    4 * (d+1)^2 + 4 * (d+3)^2 ≤ 4 * (4 * (d+2)^2) := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

end
end LinearMatroid.MaskScaleTransfer
