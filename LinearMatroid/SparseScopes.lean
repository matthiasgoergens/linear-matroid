import LinearMatroid.ScopePrices
import LinearMatroid.RivalRecursion

/-! Local steps for sparse price chains on repeated keys. -/
namespace LinearMatroid.SparseScopes

/-- A selected generator column has a private witness in its new
neighbourhood increment. An incident generator can only be later,
unless it is this column itself. -/
theorem triangular {α β : Type} (edge : α → β → Prop)
    (slot : β → Nat) (mate : β → α) (chosen : β → Prop)
    (fresh : ∀ y, chosen y → ∀ z, slot z < slot y → ¬ edge (mate y) z)
    (privateAt : ∀ y, chosen y → ∀ z, chosen z → slot z = slot y →
      edge (mate y) z → z = y)
    (y z : β) (hy : chosen y) (hz : chosen z) (ne : z ≠ y)
    (arc : edge (mate y) z) : slot y < slot z := by
  have lt : ¬slot z < slot y := fun h => fresh y hy z h arc
  have eq : slot z ≠ slot y := fun h => ne (privateAt y hy z hz h arc)
  omega

/-- The diagonal is the unique perfect matching. A permutation
moving even one witness forward would raise the slot sum. -/
theorem unique {β : Type} (slot : β → Nat) (ys : List β) (f : β → β)
    (perm : (ys.map f).Perm ys)
    (forward : ∀ y ∈ ys, f y ≠ y → slot y < slot (f y)) :
    ∀ y ∈ ys, f y = y := by
  have sums (a b : List Nat) (hp : a.Perm b) : a.sum = b.sum := by
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  have h := sums _ _ (perm.map slot)
  suffices aux : ∀ zs : List β, (∀ y ∈ zs, f y ≠ y → slot y < slot (f y)) →
      (zs.map slot).sum ≤ ((zs.map f).map slot).sum ∧
      ((zs.map slot).sum = ((zs.map f).map slot).sum → ∀ y ∈ zs, f y = y) from
    (aux ys forward).2 h.symm
  intro zs
  induction zs with
  | nil => simp
  | cons a l ih =>
    intro fw
    obtain ⟨le,eq⟩ := ih (fun y hy => fw y (by simp [hy]))
    have step := fw a (by simp)
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases fix : f a = a
    · constructor
      · rw [fix]; omega
      · intro ht y hy
        rw [fix] at ht
        rcases hy with rfl | mem
        · exact fix
        · exact eq (by omega) _ mem
    · have := step fix
      constructor
      · omega
      · intro ht; omega

/-- Contracting to generator columns preserves every winner's first
neighbour slot. -/
theorem firstSlot {β : Type} (slot : β → Nat) (adj chosen : β → Prop)
    (rep : ∀ y, adj y → ∃ z, chosen z ∧ adj z ∧ slot z ≤ slot y)
    (p : Nat) (valid : ∀ z, chosen z → adj z → p ≤ slot z)
    (y : β) (hy : adj y) : p ≤ slot y := by
  obtain ⟨z,hz,az,le⟩ := rep y hy
  exact Nat.le_trans (valid z hz az) le

/-- On a comb cut, a request either straddles an anchor next to
the cut bucket or belongs to that bucket's internal matching. -/
theorem boundary (a b u l j : Nat)
    (left : a ≤ u) (right : l ≤ b) (pre : u ≤ j) (post : j ≤ l) :
    (a < j ∧ j ≤ b) ∨ (a ≤ j ∧ j < b) ∨ (a = j ∧ b = j) := by omega

/-- A large open gap containing a sampled matching and no chain
witness must pay one distinct exception for each sampled pair.
Sum this pointwise bound over disjoint gaps. -/
theorem gap (m good bad d : Nat) (cost : m ≤ d * good)
    (missing : good ≤ bad) : m ≤ d * bad :=
  Nat.le_trans cost (Nat.mul_le_mul_left d missing)

/-- With r active pairs, a maximal pairing of their indices leaves
at most t unmatched. Retaining one eighth of these links suffices. -/
theorem links (r t pairs hits : Nat)
    (spare : r ≤ 2*pairs+t) (many : 2*t ≤ r) (kept : pairs ≤ 8*hits) :
    r ≤ 32*hits := by omega

end LinearMatroid.SparseScopes

namespace LinearMatroid.SparseScopes

/-- Two anchor indices per spine cut suffice, with no decrease as
the route moves right. -/
theorem route (a b u l j j' : Nat)
    (left : a ≤ u) (right : l ≤ b) (pre : u ≤ j) (post : j ≤ l)
    (sep : a < b) (next : j ≤ j') :
    (max (a+1) j = j ∨ max (a+1) j = j+1) ∧
    a < max (a+1) j ∧ max (a+1) j ≤ b ∧
    max (a+1) j ≤ max (a+1) j' := by omega

/-- Finite online-to-batch conversion. Counts are summed over
all tapes and all times before the next independent training row.
'fresh' counts unresolved row positions summed over those states. -/
theorem batch (rows tapes steps bits depth fresh misses : Nat)
    (budget : depth * misses ≤ tapes * (bits + steps))
    (enough : bits ≤ steps)
    (uniform : fresh = rows * misses) :
    depth * fresh ≤ rows * tapes * steps * 2 := by
  have h := Nat.mul_le_mul_left rows budget
  have g := Nat.mul_le_mul_left (rows * tapes) enough
  rw [uniform, Nat.mul_left_comm, ← Nat.mul_assoc rows tapes] at * <;> grind

end LinearMatroid.SparseScopes
