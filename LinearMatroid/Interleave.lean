import LinearMatroid.Exterior

/-! A one-sided transfer through exterior labels inserted at arbitrary gaps.
Lists are expensive first. X and Y are the two exterior parts. -/
namespace LinearMatroid.Interleave
open Classical LocalOrder
noncomputable section
variable {α : Type}

def only (f g : α → List α → Prop) := tally (fun x t => f x t ∧ ¬ g x t)

def inside (U : Mask α) (f : α → List α → Prop) :=
  tally (fun x t => U x ∧ f x t)

def miss (U : Mask α) (f : α → List α → Prop) :=
  tally (fun x t => U x ∧ ¬ f x t)

theorem account (U : Mask α)
    (a b l h f g : α → List α → Prop)
    (sand : ∀ x t, U x → (l x t → a x t ∧ f x t) ∧
      (b x t ∨ g x t → h x t))
    (supp : ∀ x t, a x t → U x) (xs : List α) :
    only a b xs + inside U l xs + inside U b xs ≤
    only f g xs + inside U a xs + inside U h xs := by
  induction xs with
  | nil => simp [only,inside,tally]
  | cons x t ih =>
    have := sand x t
    have := supp x t
    clear sand supp
    simp only [only,inside,tally] at *
    grind

theorem partition (U Y : Mask α) (p : α → List α → Prop)
    (dis : ∀ x, U x → ¬Y x) (supp : ∀ x t, p x t → U x ∨ Y x)
    (xs : List α) : inside U p xs + inside Y p xs = tally p xs ∧
      inside Y p xs + miss Y p xs = sizeOfMask Y xs := by
  induction xs with
  | nil => simp [inside,miss,sizeOfMask,tally]
  | cons x t ih =>
    have := dis x
    have := supp x t
    clear dis supp
    simp only [inside,miss,sizeOfMask,tally] at *
    grind

def extra (U Y : Mask α) := fun x => U x ∨ Y x

theorem transfer (A B : Rank α) (U X Y : Mask α)
    (uy : ∀ x, U x → ¬ Y x)
    (cover : ∀ x, X x ∨ U x ∨ Y x)
    (xs : List α)
    (spans : A.r (pool X U xs) = A.r (pool X (extra U Y) xs))
    (indep : B.r Y = sizeOfMask Y xs)
    (full : ∀ x, x ∈ xs) :
    only (pick A X U) (pick B Y U) xs ≤
      only (takeItem A allItems) (takeItem B allItems) xs +
      inside Y (pick A X (extra U Y)) xs + miss Y (takeItem B (extra U Y)) xs := by
  have sand (x : α) (t : List α) (inU : U x) :
      (pick A X (extra U Y) x t → pick A X U x t ∧ takeItem A allItems x t) ∧
      (pick B Y U x t ∨ takeItem B allItems x t → takeItem B (extra U Y) x t) := by
    constructor
    · intro h
      refine ⟨⟨inU, Rank.smaller ?_ h.2⟩, trivial, Rank.smaller ?_ h.2⟩
      · intro y hy
        exact hy.imp_right (fun z => ⟨z.1, Or.inl z.2⟩)
      · intro y hy
        exact (cover y).imp_right (fun z => ⟨hy.1,z⟩)
    · rintro (h|h)
      · refine ⟨Or.inl inU, Rank.smaller ?_ h.2⟩
        intro y hy
        exact hy.2.elim (fun z => .inr ⟨hy.1,z⟩) Or.inl
      · exact restrict_take (fun _ _ => trivial) (Or.inl inU) h
  have eq : seen (extra U Y) xs = pool Y U xs := by
    funext x
    simp only [seen,extra,pool,full,true_and,or_comm]
  have aa : inside U (pick A X U) xs = tally (pick A X U) xs := by
    simp [inside,pick]; rfl
  have bb : inside U (pick B Y U) xs = tally (pick B Y U) xs := by
    simp [inside,pick]; rfl
  have := account U _ _ _ _ _ _ sand (fun _ _ h => h.1) xs
  have := (partition U Y (pick A X (extra U Y)) uy (fun _ _ h => h.1) xs).1
  obtain ⟨bp,bm⟩ := partition U Y (takeItem B (extra U Y)) uy (fun _ _ h => h.1) xs
  have := total A X U xs
  have := total A X (extra U Y) xs
  have := total B Y U xs
  have hb := greedy_rank B (extra U Y) xs
  rw [eq] at hb
  omega
end
end LinearMatroid.Interleave

namespace LinearMatroid.Interleave
variable {α : Type}

/-- A directed cycle must lie among the two disagreements and the
exterior. The common winners have no incoming arcs, the common
losers no outgoing arcs. -/
def rel (U G H : Mask α) (x y : α) :=
  (U x → G x) ∧ (U y → ¬G y) ∨ (U x → H x) ∧ (U y → ¬H y)

theorem cycleVertex {U G H : Mask α} {x y z : α}
    (incoming : rel U G H x y) (outgoing : rel U G H y z)
    (inside : U y) : ¬ (G y ↔ H y) := by
  unfold rel at *
  grind

/-- In a fixed retained order an exterior label fits iff all its
incoming neighbours precede all its outgoing neighbours. A gap g
comes after positions less than g and before positions at least g. -/
theorem gap (pos : α → Nat) (n : Nat) (bound : ∀ x, pos x < n)
    (left right : Mask α) :
    (∃ g, g ≤ n ∧ (∀ x, left x → pos x < g) ∧ (∀ y, right y → g ≤ pos y)) ↔
    (∀ x y, left x → right y → pos x < pos y) := by
  constructor
  · rintro ⟨g,_,l,r⟩ x y hx hy
    exact Nat.lt_of_lt_of_le (l x hx) (r y hy)
  · intro h
    suffices aux : ∀ k, (∀ y, right y → k ≤ pos y) → k ≤ n →
        ∃ g, g ≤ n ∧ (∀ x, left x → pos x < g) ∧ (∀ y, right y → g ≤ pos y) by
      exact aux 0 (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
    intro k hk kn
    induction diff : n-k generalizing k with
    | zero => exact ⟨k,kn,fun x _ => by have := bound x; omega,hk⟩
    | succ m ih =>
      by_cases all : ∀ x, left x → pos x < k
      · exact ⟨k,kn,all,hk⟩
      · obtain ⟨x,hx⟩ := Classical.not_forall.mp all
        have l : left x := Classical.byContradiction fun no => hx (fun a => (no a).elim)
        have ge : k ≤ pos x := Nat.le_of_not_gt fun lt => hx (fun _ => lt)
        exact ih (k+1) (fun y hy => by have := h x y l hy; omega) (by omega) (by omega)
end LinearMatroid.Interleave
