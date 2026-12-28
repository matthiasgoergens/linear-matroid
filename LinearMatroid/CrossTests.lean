import Std

/-! A test chosen by one candidate checks obligations of the other.
Lists can repeat candidates to represent rational distributions. -/
namespace LinearMatroid.CrossTests
open Classical
noncomputable section
variable {V A : Type}

def Cross (asks needs : A → V → V → Prop) (a b : A) (x y : V) :=
  (asks a x y ∧ needs b x y) ∨ (asks b x y ∧ needs a x y)

def Refutes (asks needs : A → V → V → Prop) (rank : V → Nat) (a b : A) :=
  ∃ x y, asks a x y ∧ needs b x y ∧ ¬rank x < rank y

/-- A path with at least one arc. -/
inductive Path (R : V → V → Prop) : V → V → Prop where
  | arc {x y} (e : R x y) : Path R x y
  | more {x y z} (e : R x y) (p : Path R y z) : Path R x z

theorem uphill (R : V → V → Prop) (rank : V → Nat)
    (up : ∀ x y, R x y → rank x < rank y) {x y} (p : Path R x y) :
    rank x < rank y := by
  induction p with
  | arc e => exact up _ _ e
  | more e _ ih => exact Nat.lt_trans (up _ _ e) ih

def conflict (asks needs : A → V → V → Prop) (a b : A) :=
  ∃ x, Path (Cross asks needs a b) x x

theorem kill (asks needs : A → V → V → Prop) (rank : V → Nat) (a b : A)
    (h : conflict asks needs a b) :
    Refutes asks needs rank a b ∨ Refutes asks needs rank b a := by
  obtain ⟨x,p⟩ := h
  apply Classical.byContradiction
  intro bad
  apply Nat.lt_irrefl (rank x)
  apply uphill _ rank _ p
  intro u v e
  apply Classical.byContradiction
  intro rev
  rcases e with ⟨q,r⟩ | ⟨q,r⟩
  · exact bad (.inl ⟨u,v,q,r,rev⟩)
  · exact bad (.inr ⟨u,v,q,r,rev⟩)

def count (P : A → Prop) (xs : List A) : Nat :=
  (xs.map fun a => if P a then 1 else 0).sum

def pairs (P : A → A → Prop) (xs ys : List A) :=
  (xs.map fun a => count (P a) ys).sum

theorem transpose (P : A → A → Prop) (xs ys : List A) :
    pairs P xs ys = pairs (fun a b => P b a) ys xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [pairs, count] at *
                      omega
  | cons x xs ih =>
    have step (zs : List A) :
        pairs (fun a b => P b a) zs (x::xs) =
        count (P x) zs + pairs (fun a b => P b a) zs xs := by
      induction zs with
      | nil => simp [pairs,count]
      | cons z zs hz =>
        simp only [pairs,count,List.map_cons,List.sum_cons] at *
        omega
    rw [step, ← ih]
    simp [pairs]

theorem split (C F : A → A → Prop) (xs ys : List A)
    (h : ∀ a b, C a b → F a b ∨ F b a) :
    pairs C xs ys ≤ pairs F xs ys + pairs (fun a b => F b a) xs ys := by
  have row (a : A) : count (C a) ys ≤ count (F a) ys + count (fun b => F b a) ys := by
    induction ys with
    | nil => simp [count]
    | cons b ys ih =>
      have := h a b
      simp only [count,List.map_cons,List.sum_cons] at *
      split <;> split <;> split <;> first | omega | grind
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    have := row a
    simp only [pairs,List.map_cons,List.sum_cons] at *
    omega

/-- Fixed actual order. The two candidates are independent uniform
draws from the same multiset, so only one test needs to be run. -/
theorem elimination (asks needs : A → V → V → Prop) (rank : V → Nat) (xs : List A) :
    pairs (conflict asks needs) xs xs ≤ 2 * pairs (Refutes asks needs rank) xs xs := by
  have h := split _ _ xs xs (kill asks needs rank)
  rw [← transpose (Refutes asks needs rank) xs xs] at h
  omega

end
end LinearMatroid.CrossTests
