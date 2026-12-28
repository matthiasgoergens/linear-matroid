import LinearMatroid.Expiry
import LinearMatroid.ThinView

/-! A late sample in a decoded expiry component can replay many rows.
The information inequalities are inputs to the final accounting. -/
namespace LinearMatroid.GroupReplay
open SealForest
variable {α : Type}

/-- The decoder only knows the degrees and directed graph. Every queried
pivot cut is constant on the caller's bracket [lo x,hi x]. -/
theorem proxy [DecidableEq α] (block p lo hi : α → Nat) (V : List α)
    (nd : V.Nodup) (E F : List (α × α))
    (endsE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (endsF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (internal : ∀ e ∈ E, block e.1 = block e.2)
    (ordered : ∀ e ∈ F, block e.1 ≤ block e.2)
    (left : (F.map Prod.fst).Perm (E.map Prod.fst))
    (right : (F.map Prod.snd).Perm (E.map Prod.snd))
    (acyclicE : Acyclic E)
    (spans : ∀ x ∈ V, ∀ y ∈ V, block x = block y → Reach E x y)
    (acyclicF : Acyclic F)
    (upper : ∀ x ∈ V, ∀ y ∈ V, block x = block y → p y ≤ hi x)
    (valid : ∀ x ∈ V, lo x ≤ p x)
    (x y : α) (hx : x ∈ V) (hy : y ∈ V) (same : Reach F x y)
    (late : p x ≤ p y) (cut : Nat) (test : cut ≤ lo x ∨ hi x < cut) :
    (p x < cut ↔ p y < cut) := by
  have id := (blocks_recovered block V nd E F endsE endsF internal ordered
    left right acyclicE spans acyclicF x hx y hy).mp same
  have := upper x hx y hy id
  have := valid x hx
  omega

/-- Use a suffix of d witnesses for all rows in the prefix. -/
theorem prefixHit (pre suf : List α) (p : α → Nat)
    (sorted : (pre ++ suf).Pairwise (fun x y => p x ≤ p y))
    (sample : α → Prop) (hit : ∃ y ∈ suf, sample y)
    (z : α) (last : ∀ y ∈ pre ++ suf, sample y → p y ≤ p z) :
    ∀ x ∈ pre, p x ≤ p z := by
  obtain ⟨y,hy,sy⟩ := hit
  intro x hx
  exact Nat.le_trans ((List.pairwise_append.mp sorted).2.2 x hx y hy)
    (last y (List.mem_append_right _ hy) sy)

/-- Skip costly local solves below the score threshold. Counts can be
scaled by two to accommodate half-integral savings. -/
theorem small (s smallMass score pivots f volume : Nat)
    (witness : 2048*smallMass ≤ 4096*score + 70*s)
    (chain : 2048*pivots ≤ 2048*f+s)
    (choice : 2048*score ≤ s ∨ score ≤ 2*f)
    (localCost : volume = 0 ∨ (volume ≤ s ∧ s ≤ 4096*f)) :
    8*(smallMass+pivots) ≤ 40*f+s ∧ volume ≤ 4096*f := by omega

/-- At most one sixteenth more mass from the tails of the large groups. -/
theorem rich (s smallMass pivots tails f : Nat)
    (loss : 8*(smallMass+pivots) ≤ 40*f+s) (tail : 16*tails ≤ s) :
    16*(s-smallMass-pivots-tails) + 80*f ≥ 13*s := by omega

/-- One contracting view or two views with high combined coverage.
All volume terms are already multiplied by the gap parameter m. -/
theorem one (v q f hits entropy privateH info fee overhead : Rat)
    (output : v-q ≤ entropy) (pivots : 8*q ≤ 8*f+v)
    (coverage : 39*v ≤ 64*hits+240*f)
    (code : privateH ≤ v-hits+overhead)
    (chain : entropy = privateH+info)
    (contract : 4*info ≤ entropy+4*fee) :
    17*v ≤ 64*(overhead+fee)+288*f := by grind

theorem two (v q f hits entropy privateSum fee overhead : Rat)
    (output : v-q ≤ entropy) (pivots : 8*q ≤ 8*f+v)
    (coverage : 39*v ≤ 32*hits+240*f)
    (code : privateSum ≤ 2*v-hits+overhead)
    (chain : entropy ≤ privateSum+fee) :
    3*v ≤ 32*(overhead+fee)+272*f := by grind

end LinearMatroid.GroupReplay
