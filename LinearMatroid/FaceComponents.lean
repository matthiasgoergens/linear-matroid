import LinearMatroid.SwapComponents

/-! Prefix counts without a common reference, and the obstruction
for a common reference in the doubled-spoke construction. -/
namespace LinearMatroid.FaceComponents
open Classical SwapComponents
variable {α : Type} {M : Rank α} {p : α → α → Prop} {B : Mask α}

/-- A legal scan, counting its winning labels belonging to B. -/
inductive Scan (M : Rank α) (p : α → α → Prop) (B : Mask α) : Mask α → Nat → Prop
  | start : Scan M p B (fun _ => False) 0
  | next {S : Mask α} {n : Nat} (prev : Scan M p B S n) (x : α)
      (legal : avail p S x) : Scan M p B (add x S) (n + jump M B S x)

theorem invariant (hc : closed M p B) (irr : ∀ x, ¬ p x x)
    (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs)
    {S : Mask α} {n : Nat} (scan : Scan M p B S n) :
    ideal p S ∧ value M B xs S = n := by
  induction scan with
  | start =>
    refine ⟨fun _ _ _ h => False.elim h,?_⟩
    clear ord full
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold value at *
      rw [integrate,show erase (fun _ => False) x = (fun _ => False) by
        funext z; simp [erase]]
      simp [ih]
  | @next S n prev x legal ih =>
    refine ⟨?_,?_⟩
    · intro a b e h
      rcases h with rfl|m
      · exact Or.inr (legal.2 a e)
      · exact Or.inr (ih.1 a b e m)
    · rw [increment hc irr xs ord S ih.1 (fun z _ => full z) x (full x) legal,ih.2]

theorem allTight (hc : closed M p B) (irr : ∀ x, ¬ p x x)
    (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs)
    {n : Nat} (one : Scan M p B allItems (M.r B)) (other : Scan M p B allItems n) :
    n = M.r B :=
  (invariant hc irr xs ord full other).2.symm.trans (invariant hc irr xs ord full one).2

/-- Outside the cover, each spoke support is monochromatic.
If the two colours differ the surviving supports are disjoint.
Their symmetric difference is the rim support. -/
theorem bridge {β : Type} (colour : α → β) (C U V : Mask α)
    (a b d : β)
    (left : ∀ x, U x → ¬ C x → colour x = a)
    (right : ∀ x, V x → ¬ C x → colour x = b)
    (rim : ∀ x, ¬(U x ↔ V x) → ¬ C x → colour x = d)
    (l : ∃ x, U x ∧ ¬ C x) (r : ∃ x, V x ∧ ¬ C x) : a = b := by
  obtain ⟨x,hx,cx⟩ := l
  obtain ⟨y,hy,cy⟩ := r
  by_cases s : V x
  · exact (left x hx cx).symm.trans (right x s cx)
  by_cases t : U y
  · exact (left y t cy).symm.trans (right y hy cy)
  have := rim x (fun e => s (e.mp hx)) cx
  have := rim y (fun e => t (e.mpr hy)) cy
  grind

end LinearMatroid.FaceComponents
