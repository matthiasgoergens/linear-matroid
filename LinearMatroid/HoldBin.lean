import LinearMatroid.PairVote

/-! Drawing two individually eligible labels and recycling the loser.
Active sizes are measured after purging all newly spanned labels. -/
namespace LinearMatroid.HoldBin

/-- One comparison buys one rank increase. Purging and moving the
holding bin do not increase the comparison count. -/
inductive Finish : Nat → Nat → Prop
  | done : Finish 0 0
  | single (r c) : Finish r c → Finish (r+1) c
  | pair (r c) : Finish r c → Finish (r+1) (c+1)

theorem cost {r c} (run : Finish r c) : c ≤ r := by
  induction run <;> omega

/-- A pass consumes disjoint pairs plus at most one carry. -/
theorem shrink {n pairs carry next h : Nat}
    (size : n ≤ 2^(h+1)) (used : 2*pairs+carry ≤ n)
    (one : carry ≤ 1) (held : next ≤ pairs+carry) : next ≤ 2^h := by
  rw [Nat.pow_succ] at size
  omega

/-- Before the second draw at most five eligible partners can belong
to the same six-label summand. -/
theorem hazard (same m j : Nat) (group : same ≤ 5) (band : 2^j ≤ m-1) :
    same * 2^j ≤ 5 * (m-1) := Nat.mul_le_mul group band

/-- At most one comparison at each active size in this band. -/
theorem bandCount (l : List Nat) (j : Nat) (uniq : l.Nodup)
    (bounds : ∀ m ∈ l, 2^j ≤ m-1 ∧ m-1 < 2^(j+1)) :
    l.length ≤ 2^j := by
  have sub : l ⊆ List.range' (2^j+1) (2^j) := by
    intro m h
    have b := bounds m h
    rw [Nat.pow_succ] at b
    have pos : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
    apply List.mem_range'.mpr
    refine ⟨m-(2^j+1), ?_, ?_⟩ <;> omega
  simpa using uniq.length_le_of_subset sub

/-- The untruncated process can run to completion for analysis.
All span decisions until the last required acceptance agree. -/
theorem cap (r s k : Nat) (live : r < k) :
    min r k < min s k ↔ r < s := by omega

/-- Against a uniformly ordered reference copy, charge at most
three extra hits if this copy ever compares internally. -/
theorem coupling (actual reference touched : Nat)
    (bounded : actual ≤ 3) (agree : touched = 0 → actual = reference) :
    actual ≤ reference + 3*touched := by
  by_cases h : touched = 0 <;> grind

/-- Expected counts cleared by a common positive denominator. -/
theorem gap (t h den score : Nat) (pos : 0 < den)
    (large : 900*h^2 + 30 < t)
    (bound : 60*score ≤ (89*t + 900*h^2 + 60)*den) :
    2*score < (3*t+1)*den := by
  have a := Nat.mul_lt_mul_of_pos_right large pos
  simp only [Nat.add_mul,Nat.mul_assoc] at a bound ⊢
  omega

theorem concrete : 6*2^20+2 ≤ 2^23 ∧ 900*23^2+30 < (2:Nat)^20 := by decide

end LinearMatroid.HoldBin

namespace LinearMatroid.HoldBin

/-- A partition co-locating every small circuit preserves the entire
independence test up to the chosen threshold. Lists represent sets
without repeated labels. -/
theorem localTest {V I : Type} [DecidableEq I] (group : V → I)
    (ok circuit : List V → Prop) (limit : Nat)
    (hereditary : ∀ xs ys : List V, xs ⊆ ys → ok ys → ok xs)
    (witness : ∀ xs : List V, xs.Nodup → ¬ok xs →
      ∃ c : List V, c.Nodup ∧ c ⊆ xs ∧ circuit c)
    (bad : ∀ c, circuit c → ¬ok c)
    (inside : ∀ c, circuit c → c.length ≤ limit →
      ∃ i, ∀ x ∈ c, group x = i)
    (xs : List V) (nodup : xs.Nodup) (small : xs.length ≤ limit) :
    ok xs ↔ ∀ i, ok (xs.filter fun x => decide (group x = i)) := by
  constructor
  · intro h i
    exact hereditary _ xs (fun _ m => (List.mem_filter.mp m).1) h
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨c,u,s,m⟩ := witness xs nodup no
    obtain ⟨i,hi⟩ := inside c m (Nat.le_trans (u.length_le_of_subset s) small)
    apply bad c m
    apply hereditary _ _ _ (h i)
    intro x a
    exact List.mem_filter.mpr ⟨s a,decide_eq_true (hi x a)⟩

end LinearMatroid.HoldBin
