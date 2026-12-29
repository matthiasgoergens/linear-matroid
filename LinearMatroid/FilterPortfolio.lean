import Std

/-! Counting with changed measure. Use integer masses and clear denominators.
The second lemma uses aggregate child sizes, scaling the parent and its
error count by the number of pairs of indices as well. -/
namespace LinearMatroid.FilterPortfolio

private theorem add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y t ih => simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add] at ih ⊢; exact ih
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [add ys (f x) (fun y => (t.map (fun z => f z y)).sum)]

private theorem scaled {α : Type} (xs : List α) (f g : α → Nat) (a b : Nat)
    (h : ∀ x ∈ xs, a * f x ≤ b * g x) :
    a * (xs.map f).sum ≤ b * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- The input list contains only bad cylinders. Tilted masses can
overlap, provided that their total at each point is controlled. -/
theorem transfer {α β : Type} (bad : List α) (points : List β)
    (old : α → Nat) (tilt : α → β → Nat) (mass : β → Nat) (a b m : Nat)
    (boost : ∀ c ∈ bad, a * old c ≤ b * (points.map (tilt c)).sum)
    (overlap : ∀ x ∈ points, (bad.map (fun c => tilt c x)).sum ≤ m * mass x) :
    a * (bad.map old).sum ≤ b * (m * (points.map mass).sum) := by
  have h := scaled bad old (fun c => (points.map (tilt c)).sum) a b boost
  rw [swap bad points tilt] at h
  have h' := scaled points (fun x => (bad.map (fun c => tilt c x)).sum) mass 1 m
    (fun x hx => by rw [Nat.one_mul]; exact overlap x hx)
  rw [Nat.one_mul] at h'
  exact Nat.le_trans h (Nat.mul_le_mul_left b h')

theorem shrink (n r err s t u v : Nat) (rank : 2*r ≤ n) (miss : 96*err ≤ n)
    (outer : 16*s + r = n) (inner : 4*t = r+s)
    (us : 2048*u ≤ 16*2048*err + 16*n)
    (vs : 2048*v ≤ 4*2048*(s+err) + 4*n) :
    64*(t+v+r+u) ≤ 63*n := by omega

end LinearMatroid.FilterPortfolio
