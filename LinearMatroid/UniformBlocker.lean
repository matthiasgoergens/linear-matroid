import LinearMatroid.TicketCover

/-! A single late row may change its interval without changing earlier
pivots. This lets every hypothetical interval use the same victim bill. -/
namespace LinearMatroid.UniformBlocker
open PivotCover
variable {α : Type} (g h : α → α → Prop)

/-- When only the edges touching r change, the live flags away from r
agree up to the visit to r. -/
theorem before (r : α) (same : ∀ a b, a ≠ r → b ≠ r → (g a b ↔ h a b))
    (xs : List α) (late : r ∉ xs) (s t : α → Prop)
    (eq : ∀ a, a ≠ r → (s a ↔ t a)) (v : α) (ne : v ≠ r) :
    live g s xs v ↔ live h t xs v := by
  induction xs generalizing s t with
  | nil => exact eq v ne
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at late
    apply ih late.2
    intro y hy
    have hx := Ne.symm late.1
    simp only [step,eq x hx,eq y hy,same x y hx hy]

/-- Reusing a kept key when the interval of the unvisited row changes. -/
theorem overwrite (r k : α) (ne : k ≠ r)
    (same : ∀ a b, a ≠ r → b ≠ r → (g a b ↔ h a b))
    (xs ys : List α) (late : r ∉ xs) (fresh : k ∉ xs)
    (quiet : ∀ a ∈ xs, ¬ h a r) (edge : h k r)
    (old : live g (fun _ => True) xs k) :
    kills h (fun _ => True) k r (xs ++ k :: ys) := by
  apply (TicketCover.first h _ k r xs ys edge fresh).2
  refine ⟨(before g h r same xs late _ _ (fun _ _ => Iff.rfl) k ne).mp old,?_⟩
  rw [batch h _ xs r late]
  refine ⟨trivial,fun x m => quiet x ?_⟩
  clear old quiet
  generalize (fun _ : α => True) = s at m
  induction xs generalizing s with
  | nil => simp [kept] at m
  | cons y xs ih =>
    rw [kept] at m
    simp only [List.mem_cons,not_or] at late fresh
    split at m
    · rcases List.mem_cons.mp m with e|e
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons.mpr (.inr (ih late.2 fresh.2 _ e))
    · exact List.mem_cons.mpr (.inr (ih late.2 fresh.2 _ m))

/-- For fixed other arrivals, inserting a key later can only turn a
kept key into a victim, never the reverse. -/
theorem later (s : α → Prop) (a b : List α) (k : α)
    (lost : ¬ live g s a k) : ¬ live g s (a ++ b) k := by
  unfold live at *
  rw [List.foldl_append]
  exact fun q => lost (shrink g _ b k q)

/-- Early positions form a prefix, victim positions a suffix.
Numerator form of the negative correlation. -/
theorem overlap (n early safe : Nat) (e : early ≤ n) :
    (early-safe)*n ≤ early*(n-safe) := by
  by_cases h : early ≤ safe
  · simp [Nat.sub_eq_zero_of_le h]
  rw [Nat.sub_mul,Nat.mul_sub]
  exact Nat.sub_le_sub_left (by rw [Nat.mul_comm safe]; exact Nat.mul_le_mul_right safe e) _

/-- At scale d, starts are separated by 16 and d is a multiple of 16.
A key index can be in at most d/16 intervals. -/
theorem spacing (i j y d : Nat) (lo : 16*j ≤ y) (hi : y < 16*i+16*d) :
    j < i+d := by omega

/-- The score band identifies its scale. -/
theorem disjoint (offset d D : Nat) (sep : 2*d ≤ D)
    (inside : offset < d) (other : D ≤ 2*offset) : False := by omega

end LinearMatroid.UniformBlocker
