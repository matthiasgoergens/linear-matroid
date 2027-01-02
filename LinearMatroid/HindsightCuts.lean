import LinearMatroid.HiddenHierarchy

/-! How much can a second system of interval cuts lower test ranks? -/
namespace LinearMatroid.HindsightCuts
open Freeze
variable {α : Type}

inductive Tree (α : Type) where
  | cell (I : Mask α)
  | split (l r : Tree α)

def items : Tree α → Mask α
  | .cell I => I
  | .split l r => join (items l) (items r)

def test (X I : Mask α) : Mask α := fun i => X i ∧ I i

variable (M : Rank α)

def single (P X I : Mask α) := M.r (join P (test X I)) - M.r P

def slices (P X : Mask α) : Tree α → Nat
  | .cell I => single M P X I
  | .split l r => slices P X l + slices (join P (items l)) X r

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem refine (X : Mask α) (t : Tree α) (P : Mask α) :
    slices M P X t ≤ single M P X (items t) := by
  induction t generalizing P with
  | cell => exact Nat.le_refl _
  | split l r il ir =>
    have a := il P
    have b := ir (join P (items l))
    have h := dr M xs full (show Sub (join P (test X (items l))) (join P (items l))
      from fun _ e => Or.imp id And.right e) (test X (items r))
    rw [show join (join P (test X (items l))) (test X (items r)) =
        join P (test X (join (items l) (items r))) by
      funext i; simp only [join,test]; grind] at h
    have := HiddenHierarchy.mono M xs full
      (show Sub P (join P (test X (items l))) from fun _ => Or.inl)
    have := HiddenHierarchy.mono M xs full
      (show Sub (join P (items l)) (join (join P (items l)) (test X (items r)))
       from fun _ => Or.inl)
    simp only [slices,items,single] at *
    omega

/-- An outer partition whose leaves hold the finer subdivisions.
Charge the full marginal rank only at leaves that actually split. -/
inductive Plan (α : Type) where
  | keep (I : Mask α)
  | cut (t : Tree α)
  | pair (l r : Plan α)

def outer : Plan α → Tree α
  | .keep I => .cell I
  | .cut t => .cell (items t)
  | .pair l r => .split (outer l) (outer r)

def inner : Plan α → Tree α
  | .keep I => .cell I
  | .cut t => t
  | .pair l r => .split (inner l) (inner r)

omit xs full in
theorem same (p : Plan α) : items (inner p) = items (outer p) := by
  induction p <;> simp_all [items,inner,outer]

def charge (P : Mask α) : Plan α → Nat
  | .keep _ => 0
  | .cut t => M.r (join P (items t)) - M.r P
  | .pair l r => charge P l + charge (join P (items (outer l))) r

theorem loss (X : Mask α) (p : Plan α) (P : Mask α) :
    slices M P X (outer p) ≤ slices M P X (inner p) + charge M P p := by
  induction p generalizing P with
  | keep => simp [outer,inner,charge]
  | cut t =>
    have := HiddenHierarchy.mono M xs full
      (show Sub (join P (test X (items t))) (join P (items t))
       from fun _ e => Or.imp id And.right e)
    simp only [outer,inner,slices,single,charge]
    omega
  | pair l r il ir =>
    have := il P
    have := ir (join P (items (outer l)))
    simp only [outer,inner,slices,charge,same]
    omega

theorem decrease (X : Mask α) (p : Plan α) (P : Mask α) :
    slices M P X (inner p) ≤ slices M P X (outer p) := by
  induction p generalizing P with
  | keep => exact Nat.le_refl _
  | cut t => exact refine M xs full X t P
  | pair l r il ir =>
    simp only [inner,outer,slices,same]
    exact Nat.add_le_add (il P) (ir _)

end LinearMatroid.HindsightCuts

namespace LinearMatroid.HindsightCuts
open Classical
variable {α : Type}

/-- The restricted scan contains the surviving winners of either
full scan. Here pred describes cheaper labels, and only
the inclusion of the common cheaper labels is required. -/
def wins (M : Rank α) (pred : α → Mask α) : Mask α :=
  fun x => M.r (pred x) < M.r (add x (pred x))

private theorem countDiff (A B U D : Mask α)
    (cover : ∀ x, A x ∨ B x → U x ∨ D x) (xs : List α) :
    sizeOfMask (fun x => A x ∧ ¬ B x) xs + sizeOfMask B xs ≤
    sizeOfMask U xs + sizeOfMask D xs := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons i l ih =>
    have := cover i
    simp only [sizeOfMask,tally] at *
    grind

/-- One-sided difference at most the number of exceptions, for
any pair of scans of full rank sharing a common restricted order. -/
theorem moved (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (keep common : Mask α) (p q r : α → Mask α)
    (cp : ∀ i, keep i → Sub (r i) (p i))
    (cq : ∀ i, keep i → Sub (r i) (q i))
    (agree : ∀ i, keep i → wins M r i → common i)
    (bound : sizeOfMask common xs ≤ M.r keep)
    (basis : sizeOfMask (wins M q) xs = M.r allItems) :
    sizeOfMask (fun i => wins M p i ∧ ¬wins M q i) xs ≤
    sizeOfMask (fun i => ¬keep i) xs := by
  have h := countDiff (wins M p) (wins M q) common (fun i => ¬keep i)
    (by
      intro i w
      by_cases k : keep i
      · exact Or.inl (agree i k (w.elim (Rank.smaller (cp i k)) (Rank.smaller (cq i k))))
      · exact Or.inr k) xs
  have := HiddenHierarchy.mono M xs full (show Sub keep allItems from fun _ _ => trivial)
  omega

end LinearMatroid.HindsightCuts
