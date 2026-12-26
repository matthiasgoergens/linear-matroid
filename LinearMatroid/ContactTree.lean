import Std

/-! One compatible colour in the binary tree obstruction of PRICE_CONTACTS.md
can take both children when it skips the root, but only a single branch
below a selected root. -/
namespace LinearMatroid.ContactTree

/-- Level weights are n, n/2, ... along a branch, with zero at
the empty tree. The indexing here starts at height zero with
one node of weight one. -/
def path : Nat → Nat
  | 0 => 1
  | h+1 => 2^(h+1) + path h

theorem geometric (h : Nat) : path h + 1 = 2 * 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [path, Nat.pow_succ]; omega

/-- A path is a sufficient bound on the size of any compatible colour.
If a subtree contains the root colour, even its two child subtrees
cannot contribute more than a single path between them. -/
inductive Load : Nat → Nat → Prop
  | leaf (a : Nat) (le : a ≤ 1) : Load 0 a
  | take {h a b : Nat} (root : a ≤ 2^(h+1)) (below : b ≤ path h) : Load (h+1) (a+b)
  | skip {h a b : Nat} (l : Load h a) (r : Load h b) : Load (h+1) (a+b)

theorem cap {h a : Nat} (valid : Load h a) : a ≤ path h := by
  induction valid with
  | leaf _ le => exact le
  | take root below => rw [path]; exact Nat.add_le_add root below
  | @skip h _ _ _ _ l r => rw [path,Nat.pow_succ]; have := geometric h; omega

theorem many (h : Nat) (loads : List Nat)
    (ok : ∀ a ∈ loads, Load h a)
    (all : loads.sum = (h+1)*2^h) : h+1 ≤ 2 * loads.length := by
  have aux : ∀ xs : List Nat, (∀ a ∈ xs, Load h a) →
      xs.sum ≤ (2 * xs.length) * 2^h := by
    intro xs good
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := cap (good x (by simp))
      have := geometric h
      specialize ih (fun a ha => good a (by simp [ha]))
      rw [List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
  exact Nat.le_of_mul_le_mul_right (all ▸ aux loads ok : (h+1)*2^h ≤ (2 * loads.length) * 2^h)
    (Nat.pow_pos (by decide))
end LinearMatroid.ContactTree
