import LinearMatroid.MenuRows

namespace LinearMatroid.ProductRows
open LastBit

variable {α β : Type}

def hits (ok : α → β → Bool) (t : Tree α (List β)) (xs : List α) :=
  (xs.filter (fun x => (run t x).any (ok x))).length

/-- Scale all losses by D. Exceptional mass includes both bad
conditional laws and jumps across the intermediate size window. -/
inductive Cut (ok : α → β → Bool) (D : Nat) :
    Tree α (List β) → List α → Nat → Prop where
  | bad (t xs) : Cut ok D t xs xs.length
  | sparse (t xs) (h : ∀ k, Packing ok xs k → D * (2*k) ≤ xs.length) :
      Cut ok D t xs 0
  | diffuse (bs xs) (h : D * hits ok (.stop bs) xs ≤ xs.length) :
      Cut ok D (.stop bs) xs 0
  | fork (q : α → Bool) (l r xs i j) :
      Cut ok D l (xs.filter q) i →
      Cut ok D r (xs.filter (fun x => !q x)) j →
      Cut ok D (.ask q l r) xs (i+j)

private theorem splitHits (ok : α → β → Bool) (q : α → Bool) (l r : Tree α (List β)) (xs : List α) : hits ok (.ask q l r) xs =
        hits ok l (xs.filter q) + hits ok r (xs.filter (fun x => !q x)) := by
      unfold hits
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases h : q x <;> simp only [List.filter_cons, run, h, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at * <;> split <;>
          simp_all <;> omega

theorem transfer {ok : α → β → Bool} {D e m : Nat}
    {t : Tree α (List β)} {xs : List α} (cut : Cut ok D t xs e)
    (bound : ∀ x ∈ xs, (run t x).length ≤ m) :
    D * hits ok t xs ≤ D * (leaves t * m + e) + xs.length := by
  induction cut with
  | bad t xs =>
    have h : hits ok t xs ≤ xs.length := List.length_filter_le _ _
    exact Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_trans h (Nat.le_add_left _ _)))
      (Nat.le_add_right _ _)
  | sparse t xs h =>
    obtain ⟨k,pk,b⟩ := MenuRows.extractMenus (ok := ok) t m xs bound
    have u := Nat.mul_le_mul_left D b
    rw [Nat.mul_add] at u
    exact Nat.le_trans u (Nat.add_le_add_left (h k pk) _)
  | diffuse bs xs h => exact Nat.le_trans h (Nat.le_add_left _ _)
  | fork q l r xs i j _ _ il ir =>
    specialize il (by
      intro x hx
      obtain ⟨mem,b⟩ := List.mem_filter.mp hx
      simpa [run,b] using bound x mem)
    specialize ir (by
      intro x hx
      obtain ⟨mem,b⟩ := List.mem_filter.mp hx
      simp at b
      simpa [run,b] using bound x mem)
    have sz := (List.filter_append_perm q xs).length_eq
    rw [List.length_append] at sz
    rw [splitHits, leaves, Nat.add_mul]
    simp only [Nat.mul_add] at *
    omega

end LinearMatroid.ProductRows
