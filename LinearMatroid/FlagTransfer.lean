import LinearMatroid.InversionMatch

/-! Transfer a solver between two stable groupings, uniformly in the
internal order. The exceptional labels need only cover block changes. -/
namespace LinearMatroid.FlagTransfer
open InversionMatch
variable {α : Type}

def Grouped (base grouped : Order α) (block : α → Nat) :=
  ∀ x y, grouped.pos x < grouped.pos y ↔
    block x < block y ∨ (block x = block y ∧ base.pos x < base.pos y)

/-- An injection from lost winners to exceptional labels. The same
exception set works for every internal order, even an adversarial one. -/
theorem transfer (M : Rank α) (base p q : Order α) (a b : α → Nat)
    (hp : Grouped base p a) (hq : Grouped base q b) (bad : Mask α)
    (cores : ∀ x y, ¬ bad x → ¬ bad y → (a x < a y ↔ b x < b y)) :
    let Lost := fun x => win M p x ∧ ¬win M q x
    ∃ f : {x // Lost x} → {x // bad x}, ∀ i j, f i = f j → i = j := by
  classical
  intro Lost
  let D := {x // Lost x}
  have ex (i : D) : ∃ y, paired M p q i.val y := by
    obtain ⟨y,h,_⟩ := matching i.property.1 i.property.2
    exact ⟨y,h⟩
  let mate (i : D) := Classical.choose (ex i)
  have pair (i : D) : paired M p q i.val (mate i) := Classical.choose_spec (ex i)
  have hit (i : D) : ¬ bad i.val → bad (mate i) := by
    intro hi
    apply Classical.byContradiction
    intro hj
    obtain ⟨s,t⟩ := inversion (pair i)
    have := (hp _ _).mp s
    have := (hq _ _).mp t
    have := cores i.val (mate i) hi hj
    have := cores (mate i) i.val hj hi
    omega
  let f (i : D) : {x // bad x} :=
    if h : bad i.val then ⟨i.val,h⟩ else ⟨mate i,hit i h⟩
  refine ⟨f, ?_⟩
  intro i j eq
  have e := congrArg Subtype.val eq
  apply Subtype.ext
  dsimp only [f] at e
  split at e <;> split at e
  · exact e
  · change i.val = mate j at e
    exact False.elim ((pair j).2.1.2 (e ▸ i.property.1))
  · change mate i = j.val at e
    exact False.elim ((pair i).2.1.2 (e.symm ▸ j.property.1))
  · have h := (reversePair (pair i)).2.2
    change mate i = mate j at e
    rw [e] at h
    exact endpoint h (reversePair (pair j)).2.2 i.property.2 j.property.2

/-- Costs for two sweeps with the expansion defect charged twice. -/
theorem budgets (rank h p q low high cut : Nat)
    (sum : low + high = p + q)
    (hp : p ≤ rank + h) (hq : q ≤ rank + h)
    (merge : rank ≤ low + 4*h)
    (sweep : rank + cut ≤ high + 4*h) :
    high - low ≤ 10*h ∧ cut ≤ 10*h := by omega

theorem discarded (x y c : Nat) (hx : c ≤ x) (hy : c ≤ y)
    (no : ¬ (x < 2*c ∧ y < 2*c)) :
    c ≤ min c (x-c) + min c (y-c) := by omega

end LinearMatroid.FlagTransfer
