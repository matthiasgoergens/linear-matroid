import Std

/-! Local invariants for packing interleaved subtrees. A packet is
identified by its representative. Rank is the actual strict order.
The leftmost representative remains live. -/
namespace LinearMatroid.RunPackets
variable {α : Type}

/-- Within a child every live key is between its representative
and all later representatives of that child. -/
structure Pack (α : Type) where
  r : α → Nat
  owner : α → α
  child : α → Nat
  live : α → Prop
  same (x : α) : child (owner x) = child x
  lower (x : α) : live x → r (owner x) ≤ r x
  upper (x y : α) : live x → child x = child y →
    r (owner x) < r (owner y) → r x < r (owner y)

namespace Pack
variable (P : Pack α)

/-- Omit live entries beyond a sibling interruption. -/
def good (x : α) := P.live x ∧ ∀ z, P.child z ≠ P.child x →
  P.r (P.owner x) < P.r z → P.r x < P.r z

theorem merged (x y : α) (ok : P.good x)
    (lt : P.r (P.owner x) < P.r (P.owner y)) : P.r x < P.r (P.owner y) := by
  by_cases h : P.child x = P.child y
  · exact P.upper x y ok.1 h lt
  · exact ok.2 (P.owner y) (by rw [P.same]; exact Ne.symm h) lt

/-- A nonempty run gap can spoil at most one packet. Its left
boundary lies weakly after the representative and before the spill. -/
theorem onePacket (x y : α) (u : Nat) (sameChild : P.child x = P.child y)
    (hx : P.live x) (hy : P.live y)
    (lx : P.r (P.owner x) ≤ u) (rx : u < P.r x)
    (ly : P.r (P.owner y) ≤ u) (ry : u < P.r y) :
    P.r (P.owner x) = P.r (P.owner y) := by
  have := P.upper x y hx sameChild
  have := P.upper y x hy sameChild.symm
  omega

/-- Coarsen consecutive packets. The first old representative is
the new one. -/
def coarsen (first : α → α)
    (lo : ∀ a, P.r (P.owner (first a)) ≤ P.r (P.owner a))
    (sep : ∀ a b, P.r (P.owner (first a)) < P.r (P.owner (first b)) →
      P.r (P.owner a) < P.r (P.owner (first b))) : Pack α where
  r := P.r
  owner x := P.owner (first x)
  child _ := 0
  live := P.good
  same _ := rfl
  lower x hx := by
    have h := lo x
    have h' := P.lower x hx.1
    exact Nat.le_trans h h'
  upper x y hx _ h := P.merged x (first y) hx (sep _ _ h)

/-- Sorting by representatives preserves the true order on good
entries from distinct packets. -/
theorem ordered (x y : α) (hx : P.good x) (hy : P.good y)
    (h : P.r (P.owner x) < P.r (P.owner y)) : P.r x < P.r y :=
  Nat.lt_of_lt_of_le (P.merged x y hx h) (P.lower y hy.1)

/-- A newly discarded label straddles a sibling in the true order. -/
theorem spill (x : α) (hx : P.live x) (bad : ¬P.good x)
    (inj : ∀ {x y}, P.r x = P.r y → x = y) :
    ∃ z, P.child z ≠ P.child x ∧ P.r (P.owner x) < P.r z ∧ P.r z < P.r x := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨hx, ?_⟩
  intro z hz lt
  have neq : P.r z ≠ P.r x := fun eq => hz (congrArg P.child (inj eq))
  have no : ¬P.r z < P.r x := fun h => none ⟨z,hz,lt,h⟩
  omega

def rooted := ∀ x, P.live (P.owner x) ∧ P.owner (P.owner x) = P.owner x

theorem keep (root : P.rooted) (x : α) : P.good (P.owner x) := by
  refine ⟨(root x).1, ?_⟩
  intro z _ h
  rwa [(root x).2] at h

theorem rootedMerge (root : P.rooted) (first : α → α)
    (lo : ∀ a, P.r (P.owner (first a)) ≤ P.r (P.owner a))
    (sep : ∀ a b, P.r (P.owner (first a)) < P.r (P.owner (first b)) →
      P.r (P.owner a) < P.r (P.owner (first b)))
    (inj : ∀ {x y}, P.r x = P.r y → x = y) :
    (P.coarsen first lo sep).rooted := by
  intro x
  refine ⟨P.keep root (first x), ?_⟩
  let z := P.owner (first x)
  change P.owner (first z) = z
  apply inj
  have h : P.owner z = z := (root (first x)).2
  have u := lo z
  have d := sep z x
  rw [h] at u d
  change P.r (P.owner (first z)) < P.r z → P.r z < P.r z at d
  omega

end Pack

/-- The fixed budget for losses at successive heights is geometric
when the run bound grows twice as slowly as the packet allowance. -/
theorem total (charges : List Nat) (budget : Nat)
    (bound : ∀ i, (h : i < charges.length) → 2^(i+1) * charges[i] ≤ budget) :
    charges.sum ≤ budget := by
  induction charges generalizing budget with
  | nil => simp
  | cons a xs ih =>
    have top := bound 0 (by simp)
    have tail := ih (budget / 2) (by
      intro i h
      have hi := bound (i+1) (by simp [h])
      rw [List.getElem_cons_succ, Nat.pow_succ, Nat.mul_right_comm] at hi
      omega)
    simp at top
    rw [List.sum_cons]
    omega

end LinearMatroid.RunPackets
