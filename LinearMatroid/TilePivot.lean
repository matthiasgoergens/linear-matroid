import LinearMatroid.BinaryDiagonal
import LinearMatroid.SeamRepair

/-! Binary rectangle completion. R is the row type, C the challengers.
The chosen column list Z is the common summation index. -/
namespace LinearMatroid.TilePivot
open BinaryDiagonal
variable {R C : Type}

def value (A : R → C → Bool) (Z : List C) (u : Row C) (i : R) :=
  dot (A i) u Z

/-- No nontrivial linear combination of Z vanishes on the displaced rows. -/
def independent (A : R → C → Bool) (Y : R → Prop) (Z : List C) :=
  ∀ u, (∀ i, Y i → value A Z u i = false) → ∀ j ∈ Z, u j = false

/-- In the square minor replacing a retained row by x, linear
independence is tested just on the enlarged set of displaced rows. -/
theorem exchange {A : R → C → Bool} {Y : R → Prop} {Z : List C}
    (ind : independent A Y Z) (x : C) (b : R) (u : Row C)
    (fit : ∀ i, Y i → value A Z u i = A i x)
    (bad : value A Z u b ≠ A b x) :
    independent A (fun i => Y i ∨ i = b) (x :: Z) := by
  intro v ker
  have atY (i : R) (h : Y i) := ker i (.inl h)
  have atB := ker b (.inr rfl)
  simp only [value,dot] at atY
  cases bit : v x with
  | false =>
    have zero := ind v (by
      intro i h
      simpa [value,bit] using atY i h)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact bit
    · exact zero j hj
  | true =>
    have same (i : R) (h : Y i ∨ i = b) : dot (A i) v Z = A i x := by
      have e := ker i h
      simp [value,dot,bit] at e
      exact e.symm
    have zero := ind (fun j => u j ^^ v j) (by
      intro i h
      unfold value at *
      rw [linear, fit i h, same i (.inl h)]
      simp)
    apply False.elim
    apply bad
    unfold value
    rw [← same b (.inr rfl)]
    apply BinaryDiagonal.agree _ _ _ _ _ (fun _ _ => rfl)
    intro j hj
    have z := zero j hj
    simpa using z

/-- The factors A[:,Z] and u reproduce all specified entries.
Optimality is used only as the absence of improving single swaps. -/
theorem complete {A : R → C → Bool} {Y : R → Prop} {Z : List C}
    (ind : independent A Y Z) (u : C → Row C)
    (fit : ∀ x i, Y i → value A Z (u x) i = A i x)
    (keep : ∀ x ∈ Z, ∀ i, value A Z (u x) i = A i x)
    (active : R → C → Prop)
    (optimal : ∀ b x, active b x → ¬ Y b → x ∉ Z →
      ¬ independent A (fun i => Y i ∨ i = b) (x :: Z))
    (b : R) (x : C) (h : active b x) :
    value A Z (u x) b = A b x := by
  by_cases y : Y b
  · exact fit x b y
  by_cases z : x ∈ Z
  · exact keep x z b
  exact Classical.byContradiction fun bad =>
    optimal b x h y z (exchange ind x b (u x) (fit x) bad)

end LinearMatroid.TilePivot
