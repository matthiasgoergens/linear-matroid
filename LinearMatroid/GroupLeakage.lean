import LinearMatroid.Freeze

/-! Rank and probability inequalities for GROUP_LEAKAGE.md. -/
namespace LinearMatroid.GroupLeakage
open Classical Freeze
variable {α : Type}

/-- Reinsert the omitted fragments. Each contributes at least its
increment with every other fragment present. X is the fragment,
Y the original prefix without X. -/
theorem drops (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (R : Mask α) (parts : List (Mask α × Mask α)) (A : Mask α)
    (fit : ∀ p ∈ parts, join p.2 p.1 = R)
    (sep : ∀ p ∈ parts, Sub A p.2)
    (disj : parts.Pairwise (fun p q => Sub p.1 q.2))
    (inside : Sub A R) :
    M.r A + (parts.map fun p => M.r R - M.r p.2).sum ≤ M.r R := by
  induction parts generalizing A with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero]
    have h' := dr M xs full (A := A) (B := R) inside R
    rw [show join R R = R by funext x; simp [join],
        show join A R = R by funext x; exact propext ⟨fun u => u.elim (inside x) id,Or.inr⟩] at h'
    omega
  | cons p ps ih =>
    obtain ⟨pair,tail⟩ := List.pairwise_cons.mp disj
    have eq := fit p (by simp)
    have s := sep p (by simp)
    have next : Sub (join A p.1) R := by
      intro x u
      rw [← eq]
      exact Or.imp (s x) id u
    have a := ih (join A p.1) (fun q h => fit q (by simp [h]))
      (fun q h x u => u.elim (sep q (by simp [h]) x) (pair q h x)) tail next
    have b := dr M xs full s p.1
    rw [eq] at b
    have c := dr M xs full (A := A) (B := join A p.1) (fun _ u => Or.inl u) (join A p.1)
    rw [show join (join A p.1) (join A p.1) = join A p.1 by funext x; simp [join],
        show join A (join A p.1) = join A p.1 by funext x; simp [join]] at c
    simp only [List.map_cons,List.sum_cons]
    omega

theorem pattern (s u a b : Rat) (time : 0 ≤ s ∧ s ≤ u ∧ u ≤ 1/2)
    (mass : 0 ≤ a ∧ a ≤ b) :
    s*a ≤ 2*u*b ∧ (1-s)*a ≤ 2*(1-u)*b := by
  have := Rat.mul_nonneg (show 0 ≤ 2*u-s by grind) mass.1
  have := Rat.mul_nonneg (show 0 ≤ 2*u by grind) (show 0 ≤ b-a by grind)
  have := Rat.mul_nonneg (show 0 ≤ 1-2*u+s by grind) mass.1
  have := Rat.mul_nonneg (show 0 ≤ 2*(1-u) by grind) (show 0 ≤ b-a by grind)
  grind

def avg (p : Rat) (f : Mask α → Rat) (A : Mask α) : List α → Rat
| [] => f A
| x::xs => (1-p)*avg p f A xs + p*avg p f (add x A) xs

def fill (A : Mask α) : List α → Mask α
| [] => A
| x::xs => fill (add x A) xs

theorem extendsFill (A : Mask α) (xs : List α) : Sub A (fill A xs) := by
  induction xs generalizing A with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun y h => ih (add x A) y (Or.inr h)

theorem commute (A : Mask α) (x : α) (xs : List α) :
    fill (add x A) xs = add x (fill A xs) := by
  induction xs generalizing A with
  | nil => rfl
  | cons y xs ih =>
    rw [fill,fill,show add y (add x A) = add x (add y A) by
      funext z; simp [add,or_left_comm],ih]

/-- Group indices are the ground type here. Independent sampling
dominates using a single shared bit for the whole list. -/
theorem thin (p : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (f : Mask α → Rat)
    (drf : ∀ (x : α) (A B : Mask α), Sub A B →
      f (add x B) + f A ≤ f (add x A) + f B)
    (A : Mask α) (xs : List α) :
    (1-p)*f A + p*f (fill A xs) ≤ avg p f A xs := by
  induction xs generalizing A with
  | nil => simp [avg,fill]; grind
  | cons x xs ih =>
    have a := ih A
    have b := ih (add x A)
    have c := drf x A (fill A xs) (extendsFill A xs)
    rw [← commute] at c
    have h := show 0 ≤ 1-p by grind
    have gap {u v : Rat} (le : u ≤ v) : 0 ≤ v-u := by grind
    have := Rat.mul_nonneg h (gap a)
    have := Rat.mul_nonneg hp.1 (gap b)
    have := Rat.mul_nonneg (Rat.mul_nonneg hp.1 h) (gap c)
    rw [avg,fill]
    grind

end LinearMatroid.GroupLeakage
