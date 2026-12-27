import LinearMatroid.BlockPilot

/-! Exchange witnesses force disjoint positive prices in a sampled
submodular presentation. Clear the denominators with a common unit. -/
namespace LinearMatroid.AtomBarrier
open BlockPilot SplitWidth Classical
noncomputable section
variable {α β : Type}

def single (x : α) : Mask α := fun i => i = x
def empty : Mask α := fun _ => False

/-- A visible term's cost minus pay plus hidden price. -/
structure Block (α β : Type) where
  bits : List β
  u : β → Int
  nonneg : ∀ j, 0 ≤ u j
  slack : Mask α → Mask β → Int
  zero : ∀ z, slack empty z = price u bits z
  pos : ∀ X z, 0 ≤ slack X z
  sub : ∀ X Y z t, slack (meet X Y) (meet z t) +
      slack (SplitWidth.join X Y) (SplitWidth.join z t) ≤ slack X z + slack Y t

theorem meetZero (b : Block α β) {X Y z t}
    (a : b.slack X z = 0) (c : b.slack Y t = 0) :
    b.slack (meet X Y) (meet z t) = 0 := by
  have := b.sub X Y z t
  have := b.pos (meet X Y) (meet z t)
  have := b.pos (SplitWidth.join X Y) (SplitWidth.join z t)
  omega

theorem priceMono (u : β → Int) (pos : ∀ j, 0 ≤ u j) (bits : List β)
    {z t : Mask β} (sub : le z t) :
    price u bits z ≤ price u bits t := by
  induction bits with
  | nil => simp [price]
  | cons j js ih =>
    have := pos j
    have := sub j
    simp only [price,List.map_cons,List.sum_cons] at *
    split <;> split <;> first | omega | grind

theorem charged (u : β → Int) (pos : ∀ j, 0 ≤ u j) (bits : List β)
    {z t : Mask β} (sub : le z t) {j : β} (mem : j ∈ bits) (yes : t j) (off : ¬z j) :
    price u bits z + u j ≤ price u bits t := by
  induction bits with
  | nil => simp at mem
  | cons i is ih =>
    have a := priceMono u pos is sub
    simp only [price,List.map_cons,List.sum_cons] at a ⊢
    rcases List.mem_cons.mp mem with e|m
    · subst i; simp [yes,off]; omega
    specialize ih m
    have := pos i
    have := sub i
    simp only [price] at ih
    split <;> split <;> first | omega | grind

structure Witness (b : Block α β) (x : α) (unit : Int) (z : Mask β) : Prop where
  tight : b.slack (single x) z = 0
  mass : price b.u b.bits z = unit
  enough : ∀ t, b.slack (single x) t = 0 → unit ≤ price b.u b.bits t

variable {b : Block α β} {x : α} {unit : Int} {z t : Mask β} {j : β}

theorem sameSupport (a : Witness b x unit z) (c : Witness b x unit t)
    (mem : j ∈ b.bits) (pos : 0 < b.u j) (yes : z j) : t j := by
  have h := meetZero b a.tight c.tight
  rw [show meet (single x) (single x) = single x by funext i; simp [meet]] at h
  have := a.enough _ h
  have := a.mass
  apply Classical.byContradiction
  intro no
  have := charged b.u b.nonneg b.bits
    (show le (meet z t) z from fun _ h => h.1) mem yes (fun h => no h.2)
  omega

theorem forces (a : Witness b x unit z) {Y : Mask α} (tight : b.slack Y t = 0)
    (mem : j ∈ b.bits) (pos : 0 < b.u j) (yes : z j) (on : t j) : Y x := by
  apply Classical.byContradiction
  intro no
  have h := meetZero b a.tight tight
  rw [show meet (single x) Y = empty by funext i; unfold meet single empty; grind,b.zero] at h
  have q := charged b.u b.nonneg b.bits
    (show le empty (meet z t) from fun _ h => False.elim h) mem ⟨yes,on⟩ (by simp [empty])
  have := b.pos empty empty
  rw [b.zero] at this
  omega

/-- The two winners may be in different blocks. The alternative
witness for x is tight on a local input Y omitting y in y's block. -/
theorem disjoint {d : Block α β} {y : α} {s : Mask β} {Y : Mask α}
    (a : Witness b x unit z) (c : Witness d y unit s)
    (alt : Witness b x unit t) (tight : d.slack Y t = 0) (miss : ¬Y y)
    (i : j ∈ b.bits) (k : j ∈ d.bits) (p : 0 < b.u j) (q : 0 < d.u j) :
    ¬ (z j ∧ s j) :=
  fun h => miss (forces c tight k q h.2 (sameSupport a alt i p h.1))

end
end LinearMatroid.AtomBarrier
