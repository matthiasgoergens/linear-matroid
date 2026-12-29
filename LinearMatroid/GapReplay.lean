import LinearMatroid.CleanPosterior
import LinearMatroid.CellClosing

namespace LinearMatroid.GapReplay

/-- Sum over all calls. Outside the calls the expected variance cannot
increase. Only the simulator's overhead and initial preparation are extra. -/
theorem repeated (external cost q err actual start finish drop : Rat)
    (p : 0 ≤ external) (c : 0 ≤ cost) (e : 0 ≤ err)
    (diff : actual ≤ 2 * err)
    (record : 1735 * q ≤ 10000 * (external + cost) + 20010 * actual)
    (variance : start - finish ≤ 1000 * (external + cost) + 2 * err)
    (outside : drop ≤ start - finish)
    (opt : 12 * cost + 48 * err ≤ q + drop / 1000) :
    q + cost + err ≤ 32 * external := by
  have h := CleanPosterior.forced external cost 0 q err actual drop p (by grind) c e
    (by grind) record (by grind) opt
  grind

/-- The rate also bounds the entropy that can be spent per early exit. -/
theorem absorb (R q budget entropy price : Rat)
    (mass : 0 ≤ q)
    (paid : R*q ≤ budget + entropy)
    (code : entropy ≤ price*q) (small : 2*price ≤ R) :
    R*q ≤ 2*budget := by
  have := Rat.mul_le_mul_of_nonneg_right small mass
  grind

/-- A basis minimising the known part of the cost with prescribed
unknown membership is still optimal for the full bucket order. -/
theorem complete {ι : Type} (known hidden : ι → Nat) (witness decoded : ι)
    (optimal : ∀ b, known witness + hidden witness ≤ known b + hidden b)
    (fixed : hidden decoded = hidden witness)
    (best : known decoded ≤ known witness) (b : ι) :
    known decoded + hidden decoded ≤ known b + hidden b := by
  specialize optimal b
  omega

variable {α β : Type}

def collapse (f : α → β) (E : List (α × α)) :=
  E.map (fun e => (f e.1, f e.2))

/-- All known vertices at a bucket can share one representative.
Only the two endpoint histograms after this identification are needed. -/
theorem anchors (f : α → β) (bucket : β → Nat) (E F : List (α × α))
    (inside : ∀ e ∈ E, bucket (f e.1) = bucket (f e.2))
    (forward : ∀ e ∈ F, bucket (f e.1) ≤ bucket (f e.2))
    (tails : ((collapse f F).map Prod.fst).Perm ((collapse f E).map Prod.fst))
    (heads : ((collapse f F).map Prod.snd).Perm ((collapse f E).map Prod.snd)) :
    ∀ e ∈ F, bucket (f e.1) = bucket (f e.2) := by
  have h := Seal.noCross bucket (collapse f E) (collapse f F)
    (by intro e he; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he; exact inside a ha)
    (by intro e he; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he; exact forward a ha)
    tails heads
  exact fun e he => h _ (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- Bits spent on the addresses of unanchored components. -/
theorem address (sizes : List Nat) (b f depth : Nat)
    (large : ∀ m ∈ sizes, b < m) (volume : sizes.sum ≤ f) :
    b * (sizes.length * depth) ≤ f * depth := by
  have h := CellClosing.dates sizes b f large volume
  rw [← Nat.mul_assoc, Nat.mul_comm b]
  exact Nat.mul_le_mul_right depth h

open LocalOrder

/-- In the A history all other predecessors are contracted in the
auxiliary test. In the B history those contractions are actual predecessors. -/
theorem rival (M : Rank α) (X C : Mask α) (x : α) (hx : X x)
    (left right : List α)
    (before : ∀ y ∈ left, C y ∨ X y)
    (after : ∀ y, C y → y ∈ right) :
    (pick M C X x left → takeItem M allItems x left) ∧
    (¬ pick M C X x right → ¬ takeItem M allItems x right) := by
  constructor
  · intro h
    refine ⟨trivial, Rank.smaller ?_ h.2⟩
    intro y hy
    exact (before y hy.1).imp id (fun u => ⟨hy.1,u⟩)
  · intro h g
    apply h
    refine ⟨hx, Rank.smaller ?_ g.2⟩
    intro y hy
    exact ⟨hy.elim (after y) (fun u => u.1),trivial⟩

theorem gap (m r c₁ c₂ : Rat) (left : r ≤ 12*c₁)
    (right : m-r ≤ 12*c₂) : m ≤ 12*(c₁+c₂) := by grind

end LinearMatroid.GapReplay
