import LinearMatroid.PredecessorForest

/-! Reverse support queries detect parallelism after every old prefix. -/
namespace LinearMatroid.ParallelTree
open HiddenFrame PredecessorForest
variable {α : Type} {M : Rank α} {P : Mask α} {a b x : α}

/-- An incoming label becomes a loop at x. -/
theorem loopEdge (old : ¬ Sp M P a) (now : Sp M (add x P) a)
    (fresh : ¬ Sp M P x) : edge M P x (some a) none :=
  root (exch now old) fresh

/-- A pair with common later loop date becomes parallel at x. -/
theorem pairEdge (old : ¬ Sp M (add a P) b)
    (now : Sp M (add a (add x P)) b)
    (left : ¬ Sp M (add x P) a) (right : ¬ Sp M (add x P) b)
    (fresh : ¬ Sp M P x) : edge M P x (some a) (some b) := by
  have eq (s t : α) : add s (add t P) = add t (add s P) := by
    funext y; simp [add,or_left_comm]
  rw [eq a x] at now
  apply pair
  · rw [eq a b]
    exact exch now old
  · exact fun h => right (exch h fresh)
  · exact fun h => left (exch h fresh)

/-- Given a fundamental support in the basis obtained by swapping
w for a, the test for parallelism is a single date comparison. -/
theorem date (M : Rank α) (a b w : α) (S : Mask α) (le : α → α → Prop)
    (trans : ∀ i j k, le i j → le j k → le i k)
    (support : ∀ p, ¬ le w p →
      (Sp M (add a (fun z => le z p)) b ↔ ∀ z, S z → le z p))
    (x : α) (inS : S x) (last : ∀ z, S z → le z x)
    (p : α) (live : ¬ le w p) :
    Sp M (add a (fun z => le z p)) b ↔ le x p := by
  rw [support p live]
  exact ⟨fun h => h x inS, fun h z s => trans z x p (last z s) h⟩

/-- At a cut, one root class plus the nonloop classes. Each step
drops rank at most once. Class count bounds rank from above. -/
theorem exactFlag (classes ranks : Nat → Nat) (k : Nat)
    (small : ∀ i ≤ k, ranks i ≤ classes i)
    (aligned : ∀ i < k, classes (i+1) + 1 = classes i →
      ranks (i+1) + 1 = ranks i)
    (units : ∀ i < k, classes (i+1) = classes i ∨ classes (i+1) + 1 = classes i)
    (final : classes k = ranks k)
    (dec : ∀ i < k, ranks (i+1) ≤ ranks i) :
    ∀ i ≤ k, classes i = ranks i := by
  have gap (i : Nat) (hi : i < k) :
      classes i - ranks i ≤ classes (i+1) - ranks (i+1) := by
    have := dec i hi
    rcases units i hi with u|u
    · omega
    · have := aligned i hi u; omega
  have back (i : Nat) (hi : i ≤ k) : classes (k-i) = ranks (k-i) := by
    induction i with
    | zero => simpa using final
    | succ i ih =>
      have g := gap (k-(i+1)) (by omega)
      rw [show k-(i+1)+1 = k-i by omega] at g
      have := ih (by omega)
      have := small (k-(i+1)) (by omega)
      omega
  intro i hi
  simpa [Nat.sub_sub_self hi] using back (k-i) (by omega)

end LinearMatroid.ParallelTree
