import LinearMatroid.LocalOrder

namespace LinearMatroid.LoadVariation
open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- For one side of a cut the free set consists of the outsiders
inside and the rows outside. Only its complement is free in the
opposite orientation. Lists put the cheapest labels at the end. -/
def side (M : Rank α) (B S : Mask α) :=
  pick M (fun y => B y ∧ S y) (fun y => ¬ (B y ↔ S y))

def gain (M : Rank α) (B S : Mask α) (xs : List α) : Int :=
  (tally (side M B S) xs : Int) - sizeOfMask (fun y => B y ∧ ¬ S y) xs

theorem rankFormula (M : Rank α) (B S : Mask α) (xs : List α) :
    gain M B S xs =
      (M.r (fun y => (B y ∧ y ∈ xs) ∨ (S y ∧ ¬ (B y ↔ y ∈ xs))) : Int) -
      M.r (fun y => B y ∧ S y) - sizeOfMask (fun y => B y ∧ ¬ S y) xs := by
  have e := total M (fun y => B y ∧ S y) (fun y => ¬ (B y ↔ S y)) xs
  rw [show pool (fun y => B y ∧ S y) (fun y => ¬ (B y ↔ S y)) xs =
      (fun y => (B y ∧ y ∈ xs) ∨ (S y ∧ ¬ (B y ↔ y ∈ xs))) by
        funext y; simp only [pool,seen]; grind] at e
  unfold gain side
  omega

def path (M : Rank α) (B S : Mask α) (xs : List α) :=
  gain M B S xs + gain M B (fun y => ¬ S y) xs

def win (M : Rank α) (B S : Mask α) (x : α) (xs : List α) :=
  side M B S x xs ∨ side M B (fun y => ¬ S y) x xs

def up (M : Rank α) (B S : Mask α) (x : α) (xs : List α) :=
  ¬ B x ∧ win M B S x xs

theorem step (M : Rank α) (B S : Mask α) (x : α) (xs : List α) :
    path M B S (x::xs) - path M B S xs =
      (if win M B S x xs then (1:Int) else 0) - (if B x then 1 else 0) := by
  have a : side M B S x xs → ¬ (B x ↔ S x) := fun h => h.1
  have b : side M B (fun y => ¬ S y) x xs → ¬ (B x ↔ ¬ S x) := fun h => h.1
  simp only [path,gain,sizeOfMask,tally,win]
  grind

def variation (f : List α → Int) : List α → Nat
  | [] => 0
  | x::xs => (f (x::xs) - f xs).natAbs + variation f xs

theorem identity (M : Rank α) (B S : Mask α) (xs : List α) :
    (variation (path M B S) xs : Int) + path M B S xs = 2 * tally (up M B S) xs := by
  induction xs with
  | nil => simp [path,gain,tally,sizeOfMask,variation]
  | cons x xs ih =>
    rw [variation,step,tally]
    have h := step M B S x xs
    by_cases w : win M B S x xs <;> by_cases b : B x <;>
      simp [up,w,b] at h ⊢ <;> omega

theorem closed (M : Rank α) (B S : Mask α) (xs : List α)
    (h : path M B S xs = 0) :
    variation (path M B S) xs = 2 * tally (up M B S) xs := by
  have := identity M B S xs
  omega

/-- An edge is removed for one residue only. The sum of the two
incident component bills counts its cost exactly twice. -/
theorem layers (bills : List Nat) (marks cost : Nat)
    (all : ∀ c ∈ bills, marks ≤ 2*c) (budget : bills.sum ≤ cost) :
    bills.length * marks ≤ 2*cost := by
  suffices bills.length * marks ≤ 2*bills.sum by omega
  clear budget
  induction bills with
  | nil => simp
  | cons x xs ih =>
    have a := all x (by simp)
    have b := ih (fun c h => all c (by simp [h]))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

end
end LinearMatroid.LoadVariation
