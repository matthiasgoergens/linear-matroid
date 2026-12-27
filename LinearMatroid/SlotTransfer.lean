import LinearMatroid.IdealGap

/-! Transfer all prefix deficits from local predictions on active labels
to one global reference basis. See SLOT_TRANSFER.md. -/
namespace LinearMatroid.SlotTransfer
open Classical IdealGap
variable {α : Type} (M : Rank α)

/-- In the reference scan an active label sees the forced set and
all still-active labels earlier in a fixed public order. -/
def context (lo hi priority : α → Nat) (x : α) (t : Nat) : Mask α :=
  fun y => hi y < t ∨ (lo y ≤ t ∧ priority y < priority x)

def forecast (lo hi priority : α → Nat) (x : α) (t : Nat) : Prop :=
  let C := context lo hi priority x t
  M.r C < M.r (add x C)

theorem decreasing (lo hi priority : α → Nat) (x : α) {i j : Nat} (le : i ≤ j) :
    forecast M lo hi priority x j → forecast M lo hi priority x i := by
  apply Rank.smaller
  intro y
  simp only [context]
  grind

/-- The threshold may be one beyond the last slot, a public sentinel. -/
theorem threshold (F : Nat → Prop) (mono : ∀ i j, i ≤ j → F j → F i)
    (last : Nat) : ∃ k ≤ last+1, ∀ t ≤ last, F t ↔ t < k := by
  induction last with
  | zero =>
    by_cases h : F 0
    · exact ⟨1,by omega,by intro t le; have : t = 0 := (by omega); subst t; simp [h]⟩
    exact ⟨0,by omega,by intro t le; have : t = 0 := (by omega); subst t; simp [h]⟩
  | succ n ih =>
    by_cases h : F (n+1)
    · exact ⟨n+2,by omega,fun t le => ⟨fun _ => by omega,fun _ => mono t _ le h⟩⟩
    obtain ⟨k,hk,q⟩ := ih
    refine ⟨k,by omega,?_⟩
    intro t le
    by_cases ht : t ≤ n
    · exact q t ht
    have : t = n+1 := by omega
    subst t
    exact ⟨fun u => False.elim (h u),fun u => by omega⟩

/-- At the cut in slot t the reference has included the early labels
but not the late ones in that slot. -/
def placed (lo hi : Nat) (early : Prop) (t : Nat) :=
  hi < t ∨ (lo ≤ t ∧ early)

theorem slotSigns {lo hi actual t : Nat} {F : Nat → Prop}
    (mono : ∀ i j, i ≤ j → F j → F i)
    (low : lo ≤ actual) (high : actual ≤ hi)
    (inside : Prop) (pref : actual < t → inside) (post : inside → actual ≤ t) :
    (placed lo hi (F actual) t ∧ ¬ inside → F t) ∧
    (inside ∧ ¬ placed lo hi (F actual) t → ¬ F t) := by
  unfold placed
  constructor
  · rintro ⟨a,b⟩
    have le : t ≤ actual := Nat.le_of_not_gt (fun h => b (pref h))
    exact mono t actual le (a.resolve_left (by omega)).2
  · rintro ⟨a,b⟩ ft
    have := post a
    exact b (Or.inr ⟨by omega,mono actual t this ft⟩)

theorem transfer (xs : List α) (S R B W : Mask α)
    (early : ∀ x, R x → ¬ S x → W x)
    (late : ∀ x, S x → ¬ R x → ¬ W x)
    (tight : M.r R = hits xs B R)
    (ind : hits xs W R ≤ M.r R) {d : Nat}
    (localBound : M.r S ≤ hits xs W S + d) :
    M.r S ≤ hits xs B S + d := by
  have c (ys : List α) : hits ys W S + hits ys B R ≤ hits ys B S + hits ys W R := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := early x
      have := late x
      simp only [hits,sizeOfMask,tally] at *
      grind
  have := c xs
  omega
end LinearMatroid.SlotTransfer
