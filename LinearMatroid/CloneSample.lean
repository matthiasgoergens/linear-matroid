import LinearMatroid.ProjectedVariation

/-! Perturbation of a weighted Hamming penalty under partial minimisation. -/
namespace LinearMatroid.CloneSample
open SplitWidth ProjectedVariation Classical
noncomputable section
variable {α : Type}

def mass (xs : List α) (w : α → Nat) (P : Mask α) : Nat :=
  (xs.map fun i => if P i then w i else 0).sum

def dist (xs : List α) (w : α → Nat) (X A : Mask α) :=
  mass xs w (fun i => ¬ (X i ↔ A i))

def cost (h : Mask α → Int) (xs : List α) (w : α → Nat) (X A : Mask α) : Int :=
  h A + dist xs w X A

theorem mono (xs : List α) (w : α → Nat) {P Q : Mask α} (s : le P Q) :
    mass xs w P ≤ mass xs w Q := by
  unfold mass
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have := s i
    simp only [List.map_cons,List.sum_cons]
    grind

theorem joint (h : Mask α → Int)
    (sub : ∀ A B, h (meet A B) + h (join A B) ≤ h A + h B)
    (xs : List α) (w : α → Nat) : Joint (cost h xs w) := by
  intro x y xy a b
  have := sub a b
  unfold cost dist mass
  induction xs with
  | nil => simpa
  | cons i xs ih =>
    have := xy i
    simp only [List.map_cons,List.sum_cons,meet,join] at *
    by_cases u : x i <;> by_cases v : y i <;> by_cases j : a i <;>
      by_cases l : b i <;> simp [u,v,j,l] at * <;> omega

theorem diff (xs : List α) (s d : α → Nat) (X A : Mask α) :
    dist xs (fun i => s i + d i) X A + mass xs d (meet X A) =
      dist xs s X A + mass xs d (join X A) := by
  unfold dist mass
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,meet,join] at *
    by_cases u : X i <;> by_cases v : A i <;> simp [u,v] at * <;> omega

/-- Increasing all penalties by d changes greedy increments by at
most sum d in positive variation. The larger penalties can be taken
just high enough to recover h. -/
theorem recover (h : Mask α → Int)
    (sub : ∀ A B, h (meet A B) + h (join A B) ≤ h A + h B)
    (xs : List α) (s d : α → Nat) (F : Mask α → Int)
    (lo : ∀ X, Opt (cost h xs s X) (F X))
    (lip : ∀ X A, h X ≤ h A + dist xs (fun i => s i + d i) X A)
    (finiteMin : ∀ c : Mask α → Int, ∃ m, Opt c m) :
    Cap (fun X => h X - F X) (mass xs d (fun _ => True)) := by
  let t := fun i => s i + d i
  let p := fun X A => (mass xs d (join X A) : Int)
  let m X := finiteMin (fun A => cost h xs s X A + p X A)
  apply sound
  apply transfer (cost h xs s) (cost h xs t) p F h (fun X => Classical.choose (m X))
    _ (joint h sub xs s) (joint h sub xs t) lo _ (fun X => Classical.choose_spec (m X))
  · intro X A
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (mono xs d (fun _ _ => trivial))⟩
  · intro X Y xy A B ab
    exact Int.ofNat_le.mpr (mono xs d (fun i z => Or.imp (xy i) (ab i) z))
  · intro X Y xy A B ab
    have e := mono xs d (P := meet X A) (Q := meet Y B)
      (fun i z => ⟨xy i z.1,ab i z.2⟩)
    have := diff xs s d X A
    have := diff xs s d Y B
    unfold cost p t
    omega
  · intro X
    refine ⟨⟨X,?_⟩,lip X⟩
    have z : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
      clear m p lo lip
      induction xs <;> simp_all
    simp [cost,dist,mass,z]

theorem score (size target shortage signed : Int)
    (variation : target - signed ≤ 2 * shortage) :
    size - signed ≤ size - target + 2 * shortage := by omega

end
end LinearMatroid.CloneSample
