import LinearMatroid.Cover

/-! Uniform contraction tests. A yes needs at least h dearer
successors in the current suffix. -/
namespace LinearMatroid.ContractionCost
open Classical
noncomputable section
variable {α : Type}

/-- The possible strict predecessors of x in its latest placement. -/
def before (p : α → α → Prop) (x y : α) := y ≠ x ∧ ¬ p x y

theorem latest (p : α → α → Prop) (x : α)
    (trans : ∀ a b c, p a b → p b c → p a c)
    (irr : ∀ a, ¬ p a a) :
    (∀ a b, p a b → before p x b → before p x a) ∧
    (∀ a, p a x → before p x a) := by
  unfold before
  constructor
  · intro a b ab h
    exact ⟨fun e => h.2 (e ▸ ab), fun xa => h.2 (trans _ _ _ xa ab)⟩
  · intro a ax
    exact ⟨fun e => irr x (e ▸ ax), fun xa => irr x (trans _ _ _ xa ax)⟩

/-- Every genuine successor not forced by the transcript consumes
one unit of slack. The suffix includes x. -/
theorem missing (xs : List α) (p w : α → α → Prop) (x : α)
    (sound : ∀ a, p x a → w x a) (irr : ¬ w x x) (h d : Nat)
    (cert : h ≤ sizeOfMask (p x) xs)
    (tight : sizeOfMask (w x) xs ≤ h + d) :
    sizeOfMask (fun y => w x y ∧ before p x y) xs ≤ d := by
  have eq (ys : List α) : sizeOfMask (w x) ys = sizeOfMask (p x) ys +
      sizeOfMask (fun y => w x y ∧ before p x y) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have := sound y
      simp only [sizeOfMask,tally,before] at *
      grind
  have := eq xs
  omega

/-- A tail label with all its probe relations recovered lies between
the first cheaper probe and the preceding one. -/
theorem bracket (v : Nat → Nat) (known : Nat → Prop) (y j gap : Nat)
    (complete : ∀ i, known i ↔ v i < y)
    (prev : ¬ known j) (curr : known (j+1)) (near : v j ≤ v (j+1) + gap) :
    v (j+1) < y ∧ y ≤ v (j+1) + gap := by
  rw [complete] at prev curr
  omega

/-- A threshold forecast can change only within the estimation error. -/
theorem forecast (actual estimate cutoff d : Nat)
    (lo : actual ≤ estimate + d) (hi : estimate ≤ actual + d)
    (err : ¬ (actual ≤ cutoff ↔ estimate ≤ cutoff)) :
    actual ≤ cutoff + d ∧ cutoff ≤ actual + d := by omega

end
end LinearMatroid.ContractionCost
