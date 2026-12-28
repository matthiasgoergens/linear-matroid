import LinearMatroid.PredecessorForest
import LinearMatroid.MajorityCore

/-! IMPROVING_PATHS.md. A directed Hall deficit pays for a dense
auxiliary problem even with two reserved endpoints per column. -/
namespace LinearMatroid.ImprovingPaths
open HiddenFrame PredecessorForest Freeze LocalOrder
variable {α : Type} {M : Rank α} {x a b : α}

/-- Supports can use earlier paid outsiders. Rows C will be contracted. -/
theorem remaining {D T B C P : Mask α}
    (span : Sp M (join D T) x) (rows : Sub T B)
    (known : Sub D P)
    (covered : ∀ y, B y → T y → ¬ C y → ¬ P y → y = a ∨ y = b) :
    Sp M (add a (add b (join C P))) x := by
  apply up span
  intro y hy
  rcases hy with h | h
  · exact .inr (.inr (.inr (known y h)))
  by_cases c : C y
  · exact .inr (.inr (.inl c))
  by_cases p : P y
  · exact .inr (.inr (.inr p))
  exact (covered y (rows y h) h c p).elim Or.inl (fun e => .inr (.inl e))

/-- Reduce the surviving support to a graphic edge or a discard. -/
theorem classify {Y : Mask α} (span : Sp M (add a (add b Y)) x) :
    Sp M Y x ∨ edge M Y x (some a) none ∨ edge M Y x (some b) none ∨
      edge M Y x (some a) (some b) := by
  by_cases h : Sp M Y x
  · exact .inl h
  by_cases l : Sp M (add a Y) x
  · exact .inr (.inl (root l h))
  by_cases r : Sp M (add b Y) x
  · exact .inr (.inr (.inl (root r h)))
  exact .inr (.inr (.inr (pair span r l)))

/-- Paid columns may occur in tails even when omitted from a forest. -/
theorem lift (M : Rank α) (C paid kept : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (discard : ∀ x t, (∃ a, xs = a ++ x::t) → ¬ paid x → ¬ kept x →
      Sp M (pool C allItems t) x)
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) :
    (pick M C allItems x t ↔ pick M C (join paid kept) x t) ∧
    (pick M C (join paid kept) x t → takeItem M allItems x t) := by
  apply MajorityCore.reduce M C _ xs full _ x t pos
  intro y s atY win
  exact Classical.byContradiction fun h => Nat.not_lt_of_ge
    (discard y s atY (fun e => h (.inl e)) (fun e => h (.inr e))) win.2

theorem margin (n r s k u : Nat) (hr : r ≤ n) (cap : u ≤ s+k) :
    (n-r)*s + r*u ≤ n*s + r*k := by
  have h := Nat.mul_le_mul_left r cap
  rw [Nat.mul_add] at h
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right s hr
  omega

/-- Every vertex occurs in a row slots and b outsider slots. -/
theorem combine (a b heads tails rows keys loss : Nat)
    (rowTotal : rows = a*heads) (keyTotal : keys ≤ b*tails)
    (bill : b*rows ≤ a*keys + loss) :
    a*b*heads ≤ a*b*tails + loss := by
  have := Nat.mul_le_mul_left a keyTotal
  rw [rowTotal, ← Nat.mul_assoc, Nat.mul_comm b a] at bill
  rw [← Nat.mul_assoc] at this
  omega

noncomputable def count (P : Mask α) (xs : List α) : Nat := by
  classical exact (xs.filter fun x => decide (P x)).length

def follows (P Q : Mask α) : List α → Prop
  | x::y::xs => (P y → Q x) ∧ follows P Q (y::xs)
  | _ => True

/-- One more head than predecessors at most, per path. -/
theorem path (P Q : Mask α) (xs : List α)
    (arcs : follows P Q xs) :
    count P xs ≤ count Q xs + 1 := by
  classical
  suffices h : count P xs.tail ≤ count Q xs by
    cases xs with
    | nil => simp [count]
    | cons x xs =>
      simp only [List.tail_cons] at h
      unfold count at *
      rw [List.filter_cons]; split <;> simp <;> omega
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    cases xs with
    | nil => simp [count]
    | cons y ys =>
      rw [follows] at arcs
      have h := ih arcs.2
      simp only [List.tail_cons] at *
      unfold count at *
      rw [List.filter_cons, List.filter_cons (x := x)]
      have := arcs.1
      split <;> split <;> simp_all <;> omega

end LinearMatroid.ImprovingPaths
