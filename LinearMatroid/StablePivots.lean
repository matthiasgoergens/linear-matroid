import LinearMatroid.ProfileBudget
import LinearMatroid.RankProfile

namespace LinearMatroid.StablePivots
open Classical
noncomputable section
variable {α β : Type}

private theorem strictCount (xs : List α) (A B : Mask α) (s : Sub A B)
    (i : α) (m : i ∈ xs) (b : B i) (a : ¬ A i) :
    sizeOfMask A xs < sizeOfMask B xs := by
  have mono (ys : List α) : sizeOfMask A ys ≤ sizeOfMask B ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := s x
      simp only [sizeOfMask,tally] at *
      split <;> split <;> grind
  induction xs with
  | nil => contradiction
  | cons x t ih =>
    have := mono t
    have := s x
    rcases List.mem_cons.mp m with e|m
    · subst x
      simp only [sizeOfMask,tally] at *
      simp [a,b]; omega
    · specialize ih m
      simp only [sizeOfMask,tally] at *
      split <;> split <;> grind

/-- On the two error sides both projection maps preserve size.
A one-sided inclusion in each direction therefore gives equality. -/
theorem squeeze (xs : List α) (full : ∀ x, x ∈ xs)
    (U X : Mask α) (f g : Mask α → Mask α)
    (sf : sizeOfMask (f U) xs = sizeOfMask U xs)
    (sg : sizeOfMask (g X) xs = sizeOfMask X xs)
    (a : Sub (f U) X) (b : Sub (g X) U) :
    f U = X ∧ g X = U := by
  have aux (A B : Mask α) (s : Sub A B) (h : sizeOfMask B xs ≤ sizeOfMask A xs) :
      A = B := by
    funext i
    exact propext ⟨s i, fun m => by
      apply Classical.byContradiction; intro n
      exact (Nat.not_lt_of_ge h) (strictCount xs A B s i (full i) m n)⟩
  rcases Nat.le_total (sizeOfMask X xs) (sizeOfMask U xs) with h|h
  · have e := aux _ _ a (by omega)
    rw [e] at sf
    exact ⟨e,aux _ _ b (by omega)⟩
  · have e := aux _ _ b (by omega)
    rw [e] at sg
    exact ⟨aux _ _ a (by omega),e⟩

def meet (U V : Mask α) : Mask α := fun x => U x ∧ V x

/-- Put the maps on a common disjoint union of rows and outsiders.
Only inputs inside the two error sides need preserve size. -/
theorem intersection (xs : List α) (full : ∀ x, x ∈ xs)
    (U V X Y : Mask α) (f g : Mask α → Mask α)
    (mf : ∀ A B, Sub A B → Sub (f A) (f B))
    (mg : ∀ A B, Sub A B → Sub (g A) (g B))
    (sf : sizeOfMask (f (meet U V)) xs = sizeOfMask (meet U V) xs)
    (sg : sizeOfMask (g (meet X Y)) xs = sizeOfMask (meet X Y) xs)
    (a : f U = X) (b : g X = U) (c : f V = Y) (d : g Y = V) :
    f (meet U V) = meet X Y ∧ g (meet X Y) = meet U V := by
  apply squeeze xs full _ _ _ _ sf sg
  · intro i m
    exact ⟨a ▸ mf _ U (fun _ z => z.1) i m, c ▸ mf _ V (fun _ z => z.2) i m⟩
  · intro i m
    exact ⟨b ▸ mg _ X (fun _ z => z.1) i m, d ▸ mg _ Y (fun _ z => z.2) i m⟩

theorem union (xs : List α) (full : ∀ x, x ∈ xs)
    (U V X Y : Mask α) (f g : Mask α → Mask α)
    (mf : ∀ A B, Sub A B → Sub (f A) (f B))
    (mg : ∀ A B, Sub A B → Sub (g A) (g B))
    (sf : sizeOfMask (f (Freeze.join U V)) xs = sizeOfMask (Freeze.join U V) xs)
    (sg : sizeOfMask (g (Freeze.join X Y)) xs = sizeOfMask (Freeze.join X Y) xs)
    (a : f U = X) (b : g X = U) (c : f V = Y) (d : g Y = V) :
    f (Freeze.join U V) = Freeze.join X Y ∧ g (Freeze.join X Y) = Freeze.join U V := by
  have l : Sub (Freeze.join X Y) (f (Freeze.join U V)) := by
    intro i h
    rcases h with t|t
    · exact mf U _ (fun _ z => .inl z) i (a.symm ▸ t)
    · exact mf V _ (fun _ z => .inr z) i (c.symm ▸ t)
  have r : Sub (Freeze.join U V) (g (Freeze.join X Y)) := by
    intro i h
    rcases h with t|t
    · exact mg X _ (fun _ z => .inl z) i (b.symm ▸ t)
    · exact mg Y _ (fun _ z => .inr z) i (d.symm ▸ t)
  have h := squeeze xs full (f (Freeze.join U V)) (g (Freeze.join X Y))
    (fun _ => Freeze.join U V) (fun _ => Freeze.join X Y) sf.symm sg.symm r l
  exact ⟨h.2.symm,h.1.symm⟩

/-- Given two containment maps, the left endpoint of the old
interval identifies its charge. The residual starts outside X. -/
theorem pack (localStart projected residualEnd oldEnd : Nat → Nat)
    (U X Z : Mask Nat)
    (stretch : ∀ b, U b → projected b ≤ localStart b)
    (early : ∀ b, U b → localStart b < b)
    (later : ∀ b, U b → b ≤ oldEnd (projected b))
    (inj : ∀ b c, U b → U c → projected b = projected c → b = c)
    (hit : ∀ b, U b → X (projected b))
    (miss : ∀ z, Z z → ¬X z)
    (shrink : ∀ z, Z z → residualEnd z ≤ oldEnd z) :
    ∃ key : Sum {b // U b} {z // Z z} → Nat, Function.Injective key ∧
      (∀ b, key (.inl b) ≤ localStart b.val ∧ localStart b.val < b.val ∧
        b.val ≤ oldEnd (key (.inl b))) ∧
      (∀ z, key (.inr z) = z.val ∧ residualEnd z.val ≤ oldEnd (key (.inr z))) := by
  refine ⟨Sum.elim (fun b => projected b.val) (fun z => z.val), ?_,
    fun b => ⟨stretch _ b.property, early _ b.property, later _ b.property⟩,
    fun z => ⟨rfl, shrink _ z.property⟩⟩
  rintro (b|z) (c|w) eq
  · exact congrArg Sum.inl (Subtype.ext (inj _ _ b.property c.property eq))
  · exact False.elim (miss _ w.property (Eq.mp (congrArg X eq) (hit _ b.property)))
  · exact False.elim (miss _ z.property (Eq.mp (congrArg X eq.symm) (hit _ c.property)))
  · exact congrArg Sum.inr (Subtype.ext eq)

end
end LinearMatroid.StablePivots
