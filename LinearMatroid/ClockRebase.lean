import LinearMatroid.JointForest
import LinearMatroid.Flood
import LinearMatroid.KeySeal

namespace LinearMatroid.ClockRebase
open PacketGreedy
variable {α : Type}

/-- In the remaining contraction A is the next block, C the other
occurrences through the trigger. The old basis need not saturate C.
A change of basis adds a modular function to slack. -/
theorem split (old new : Slack α) (xs : List α) (full : ∀ i, i ∈ xs)
    (bot : old.val (fun _ => False) = 0) (top : old.val (fun _ => True) = 0)
    (A C : Mask α) (sat : old.val A = 0)
    (apart : ∀ y x, C y → A x → ¬ needs old y x)
    (change : new.val A + new.val C + old.val (fun x => A x ∨ C x) =
      old.val A + old.val C + new.val (fun x => A x ∨ C x))
    (greedy : new.val (fun x => A x ∨ C x) = 0) :
    new.val A = 0 ∧ new.val C = 0 := by
  let D : Mask α := fun x => ∃ y, C y ∧ needs old y x
  have tight : old.val D = 0 := by
    apply (JointForest.tight old xs full bot top D).mpr
    rintro i j ⟨y,cy,h⟩ ij
    exact ⟨y,cy,fun S t hy => ij S t (h S t hy)⟩
  have eq : (fun x => (A x ∨ C x) ∧ D x) = C := by
    funext x
    apply propext
    constructor
    · rintro ⟨a|c, y,cy,h⟩
      · exact False.elim (apart y x cy a h)
      · exact c
    · exact fun c => ⟨Or.inr c,x,c,fun _ _ h => h⟩
  have h := old.sub (fun x => A x ∨ C x) D
  rw [eq] at h
  omega

/-- The new saturated pieces exclude both directions of exchange. -/
theorem separate (s : Slack α) (A C : Mask α) (a : s.val A = 0) (c : s.val C = 0)
    (disj : ∀ x, A x → ¬ C x) (x y : α) (ax : A x) (cy : C y) :
    ¬ needs s x y ∧ ¬ needs s y x :=
  ⟨fun h => disj y (h A a ax) cy, fun h => disj x ax (h C c cy)⟩

/-- Good keys follow bad ones on tied slots. If the trigger is an
anchor, no other key has that odd slot. -/
theorem before (lo slot date : Nat)
    (clock : slot = date ∨ slot + 1 = date)
    (unique : slot + 1 = date → lo ≠ slot) :
    lo < slot ↔ lo < date := by omega

/-- One pass, with the cost of the header and the small mass terms
collected in overhead. Permanent exceptions remain in the mask. -/
theorem step (c u v rows permanent overhead : Nat)
    (code : 16*c*rows ≤ 4*c*u + overhead)
    (mask : v ≤ rows + permanent) :
    4*c*v ≤ c*u + overhead + 4*c*permanent := by
  have h := Nat.mul_le_mul_left (4*c) mask
  rw [Nat.mul_add] at h
  simp only [Nat.mul_assoc] at *
  omega
end LinearMatroid.ClockRebase
