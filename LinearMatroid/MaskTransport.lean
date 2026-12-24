import LinearMatroid.GaussianCut

/-! A dual assignment witness gives a single Lipschitz test on the
entire ground set. The metric may identify distinct labels. -/
namespace LinearMatroid.MaskTransport
open GaussianCut
variable {α : Type}

theorem minimum (ys : List α) (ne : ys ≠ []) (f : α → Rat) :
    ∃ y ∈ ys, ∀ z ∈ ys, f y ≤ f z := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : ys = []
    · subst ys; exact ⟨y,by simp,by simp⟩
    obtain ⟨w,hw,lo⟩ := ih h
    by_cases p : f y ≤ f w
    · refine ⟨y,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z; exact Rat.le_refl
      have := lo z e
      grind
    · exact ⟨w,by simp [hw],by grind⟩

/-- Tight edges of an optimal assignment stay tight for the extension. -/
theorem extend (ys : List α) (ne : ys ≠ []) (d : α → α → Rat)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (u v : α → Rat) :
    ∃ f : α → Rat, (∀ x y, f x - f y ≤ d x y) ∧
      ∀ x y, y ∈ ys → (∀ z ∈ ys, u x + v z ≤ d x z) →
        u x + v y = d x y → f x - f y = d x y := by
  let c := fun x z => d x z - v z
  let w := fun x => Classical.choose (minimum ys ne (c x))
  have mem (x : α) : w x ∈ ys := (Classical.choose_spec (minimum ys ne (c x))).1
  have lo (x z : α) (hz : z ∈ ys) : c x (w x) ≤ c x z :=
    (Classical.choose_spec (minimum ys ne (c x))).2 z hz
  let f := fun x => c x (w x)
  have lips (x y : α) : f x - f y ≤ d x y := by
    have a := lo x (w y) (mem y)
    have b := tri x y (w y)
    unfold f c at *
    grind
  refine ⟨f,lips,?_⟩
  intro x y hy feasible tight
  have a := feasible (w x) (mem x)
  have b := lo y y hy
  have e := lips x y
  have := diag y
  unfold f c at *
  grind

def cost (ps : List (α × α)) (d : α → α → Rat) :=
  sm ps (fun p => d p.1 p.2)

theorem transport (ps : List (α × α)) (ys : List α) (ne : ys ≠ [])
    (d : α → α → Rat) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (u v : α → Rat)
    (dual : ∀ p ∈ ps, p.2 ∈ ys ∧ (∀ z ∈ ys, u p.1 + v z ≤ d p.1 z) ∧
      u p.1 + v p.2 = d p.1 p.2)
    (budget : Rat)
    (test : ∀ f : α → Rat, (∀ x y, f x - f y ≤ d x y) →
      cost ps (fun x y => f x - f y) ≤ budget) :
    cost ps d ≤ budget := by
  obtain ⟨f,lips,tight⟩ := extend ys ne d diag tri u v
  have eq : cost ps (fun x y => f x - f y) = cost ps d := by
    unfold cost sm
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨hy,feas,e⟩ := dual p hp
    exact tight _ _ hy feas e
  rw [←eq]
  exact test f lips

/-- A bound on the number of short edges in any matching, plus
a transport witness, pays for the whole connectivity. -/
theorem exceptions (ps : List (α × α)) (d : α → α → Rat) (t : Rat)
    (nn : ∀ x y, 0 ≤ d x y) (m budget : Rat)
    (short : sm ps (fun p => if d p.1 p.2 < t then t else 0) ≤ m*t)
    (bill : cost ps d ≤ budget) :
    sm ps (fun _ => t) ≤ m*t + budget := by
  have a := sm_pos ps (fun p => (if d p.1 p.2 < t then t else 0) +
      d p.1 p.2 + -t) (by
    intro p
    have := nn p.1 p.2
    split <;> grind)
  have cancel : sm ps (fun _ => t) + sm ps (fun _ => -t) = 0 := by
    rw [←sm_add]
    have e : t + -t = 0 := by grind
    simp only [e,sm_zero]
  simp only [sm_add] at a
  unfold cost at bill
  grind

/-- In the disjoint-bases reduction, common local winners consume
one error bit each, as do common losers. A reversed label costs two. -/
theorem discard (d common wrong misses badPairs : Nat)
    (account : 2*common + 2*wrong = 2*misses)
    (bad : badPairs ≤ wrong) :
    d ≤ (d-common-badPairs) + misses := by omega

end LinearMatroid.MaskTransport
