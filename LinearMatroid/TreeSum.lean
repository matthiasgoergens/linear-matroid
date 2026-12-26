/-! A logarithm-free form of the tree-sum lemma of EXPANDER_RANGE.md.

For a full binary tree on `n` leaves the note claims
`Σ_{A ≠ root} min(|A|, n − |A|) ≥ n(log₂ n − log₂ 3)`. Here the same
sum is bounded below by every tangent line: for all `k`,

    (k + 1)·n ≤ Σ + 3·2^k.

Taking `k + 1 = ⌊log₂ n⌋` gives `Σ ≥ n⌊log₂ n⌋ − 3n/2`. The real
logarithm, Jensen and the note's exact constant are not formalised;
the proof is the note's: nodes above half form a root path, a subtree
hanging off it pays its own depth sum, and the path pays the rest. -/
namespace LinearMatroid.TreeSum

inductive Tree where
  | leaf
  | node (l r : Tree)

def leaves : Tree → Nat
  | .leaf => 1
  | .node l r => leaves l + leaves r

/-- The sum of the sizes of all nodes, root and leaves included. -/
def inner : Tree → Nat
  | .leaf => 1
  | .node l r => leaves l + leaves r + inner l + inner r

/-- The sum over all nodes `A` of `min(|A|, N − |A|)`. At `N = n` the
root contributes zero, so this is the note's sum. -/
def cut (N : Nat) : Tree → Nat
  | .leaf => min 1 (N - 1)
  | .node l r => min (leaves l + leaves r) (N - (leaves l + leaves r)) + cut N l + cut N r

theorem leaves_le_inner (T : Tree) : leaves T ≤ inner T := by
  cases T <;> simp only [leaves,inner] <;> omega

/-- Below half, every node counts with its own size. -/
theorem small (N : Nat) (T : Tree) (h : 2 * leaves T ≤ N) : cut N T = inner T := by
  induction T with
  | leaf => simp only [leaves,cut,inner] at *; omega
  | node l r hl hr =>
    simp only [leaves,cut,inner] at *
    rw [hl (by omega),hr (by omega)]
    omega

/-- The depth sum: `Σ_A |A| ≥ n(log₂ n + 1)`, as tangent lines. -/
theorem depth (T : Tree) (k : Nat) : (k + 1) * leaves T ≤ inner T + 2 ^ k := by
  induction T generalizing k with
  | leaf =>
    have := @Nat.lt_two_pow_self k
    simp only [leaves,inner]; omega
  | node l r hl hr =>
    cases k with
    | zero =>
      have := leaves_le_inner l
      have := leaves_le_inner r
      simp only [leaves,inner]; omega
    | succ k =>
      have a := hl k
      have b := hr k
      simp only [leaves,inner,Nat.pow_succ,Nat.add_mul,Nat.mul_add] at a b ⊢
      omega

/-- A subtree hanging above `t` path nodes is credited `t` per leaf and
spends half of the remaining budget. -/
theorem pay (T : Tree) (k t : Nat) :
    (k + 1) * leaves T + 2 ^ (k + 1 - (t + 1)) ≤
      inner T + t * leaves T + 2 ^ (k + 1 - t) := by
  by_cases h : t ≤ k
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : t + d + 1 - (t + 1) = d := by omega
    have e2 : t + d + 1 - t = d + 1 := by omega
    have := depth T d
    rw [e1,e2,Nat.pow_succ]
    simp only [Nat.add_mul] at this ⊢
    omega
  · have e1 : k + 1 - (t + 1) = 0 := by omega
    have e2 : k + 1 - t = 0 := by omega
    have := Nat.mul_le_mul_right (leaves T) (show k + 1 ≤ t by omega)
    rw [e1,e2]
    omega

theorem spine (T : Tree) (N k : Nat) (h : leaves T ≤ N) :
    ∃ t, (k + 1) * leaves T + t * (N - leaves T) + 2 ^ (k + 1 - t) ≤
      cut N T + 3 * 2 ^ k := by
  by_cases s : 2 * leaves T ≤ N
  · refine ⟨0,?_⟩
    have := depth T k
    rw [small N T s,Nat.sub_zero,Nat.pow_succ]
    omega
  induction T with
  | leaf =>
    refine ⟨0,?_⟩
    have := @Nat.lt_two_pow_self k
    simp only [leaves,cut,Nat.sub_zero,Nat.pow_succ] at *
    omega
  | node l r hl hr =>
    simp only [leaves] at h s
    have step (a b : Tree) (hb : leaves b ≤ N →
        ¬ 2 * leaves b ≤ N → ∃ t, (k + 1) * leaves b + t * (N - leaves b) +
          2 ^ (k + 1 - t) ≤ cut N b + 3 * 2 ^ k)
        (sa : 2 * leaves a ≤ N) (h : leaves a + leaves b ≤ N)
        (s : ¬ 2 * (leaves a + leaves b) ≤ N) :
        ∃ t, (k + 1) * (leaves a + leaves b) + t * (N - (leaves a + leaves b)) +
          2 ^ (k + 1 - t) ≤
          N - (leaves a + leaves b) + cut N a + cut N b + 3 * 2 ^ k := by
      have ih : ∃ t, (k + 1) * leaves b + t * (N - leaves b) +
          2 ^ (k + 1 - t) ≤ cut N b + 3 * 2 ^ k := by
        by_cases sb : 2 * leaves b ≤ N
        · refine ⟨0,?_⟩
          have := depth b k
          rw [small N b sb,Nat.sub_zero,Nat.pow_succ]
          omega
        · exact hb (by omega) sb
      obtain ⟨t,ih⟩ := ih
      refine ⟨t + 1,?_⟩
      have p := pay a k t
      have e : N - leaves b = (N - (leaves a + leaves b)) + leaves a := by omega
      rw [e] at ih
      rw [small N a sa]
      simp only [Nat.add_mul,Nat.mul_add] at ih p ⊢
      omega
    have m : min (leaves l + leaves r) (N - (leaves l + leaves r)) =
        N - (leaves l + leaves r) := by omega
    simp only [leaves,cut,m]
    by_cases sl : 2 * leaves l ≤ N
    · exact step l r hr sl h s
    · have := step r l hl (by omega) (by omega) (by omega)
      simpa [Nat.add_comm,Nat.add_left_comm] using this

/-- EXPANDER_RANGE tree-sum lemma, logarithm-free: for a full binary
tree on `n` leaves and every `k`,
`(k + 1)·n ≤ Σ_A min(|A|, n − |A|) + 3·2^k`. -/
theorem treeSum (T : Tree) (k : Nat) :
    (k + 1) * leaves T ≤ cut (leaves T) T + 3 * 2 ^ k := by
  obtain ⟨t,h⟩ := spine T (leaves T) k (Nat.le_refl _)
  simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

/-- The root contributes nothing, so `cut n` is the sum over the
non-root nodes. -/
theorem root (l r : Tree) :
    cut (leaves (.node l r)) (.node l r) =
      cut (leaves l + leaves r) l + cut (leaves l + leaves r) r := by
  simp only [leaves,cut]; omega
end LinearMatroid.TreeSum
