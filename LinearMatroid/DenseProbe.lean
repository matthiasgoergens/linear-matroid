import LinearMatroid.CocircuitProbe

/-! Counting lemmas for the two ends of a prefix in DENSE_PROBE.md.
Probabilities in the finite-sample statements use a common denominator. -/
namespace LinearMatroid.DenseProbe
open Classical CrossTests
noncomputable section
variable {α β : Type}

/-- A loser with at least r-s neighbours has a non-near neighbour
outside any prefix of size at most r-(s+d+1). -/
theorem escape (r s d size neighbours inside close : Nat)
    (gap : size + (s+d+1) ≤ r) (dense : r ≤ neighbours + s)
    (a : inside ≤ size) (b : close ≤ d) :
    inside + close < neighbours := by omega

/-- If all tested labels win, a loser cannot miss the entire test set
even after we exclude its near neighbours. -/
theorem suffix (s d tested missing close : Nat)
    (size : tested = s+d+1) (a : missing ≤ s) (b : close ≤ d) :
    missing + close < tested := by omega

/-- Upper slots enclose a true later neighbour below the test key's
right boundary. A point cannot satisfy these inequalities. -/
theorem inside (winner loser upperL upperW hi : Nat)
    (cheap : winner < loser) (slot : loser ≤ upperL)
    (before : upperL < upperW) (raw : upperW ≤ hi) :
    winner < loser ∧ loser < hi := by omega

/-- Simultaneous high probability for a large set U. Only the small
test set S pays a union bound. A failure anywhere in U must either
lose a label in S or produce a useful probe in S. -/
theorem simultaneous (S : List α) (samples : List β)
    (lose probe : α → β → Prop) (failure : β → Prop) (k : Nat)
    (rare : ∀ i ∈ S, count (lose i) samples ≤ k)
    (quiet : ∀ i ∈ S, count (probe i) samples ≤ k)
    (cover : ∀ w, failure w → (∃ i ∈ S, lose i w) ∨ (∃ i ∈ S, probe i w)) :
    count failure samples ≤ 2 * (S.length * k) := by
  have a := CocircuitProbe.unionBound lose S samples k rare
  have b := CocircuitProbe.unionBound probe S samples k quiet
  let A w := ∃ i ∈ S, lose i w
  let B w := ∃ i ∈ S, probe i w
  have add : ∀ ws : List β, count failure ws ≤ count A ws + count B ws := by
    intro ws
    induction ws with
    | nil => simp [count]
    | cons w ws ih =>
      have imp : failure w → A w ∨ B w := cover w
      simp only [count,List.map_cons,List.sum_cons] at *
      split <;> split <;> split <;> first | omega | grind
  exact Nat.le_trans (add samples) (by rw [Nat.two_mul]; exact Nat.add_le_add a b)

/-- Empty exchange rectangles have their smaller dimension bounded
by the additive rank defect, using the spanning set of size r-x. -/
theorem rectangle (r x y s rank : Nat)
    (rows : x ≤ r) (span : rank ≤ r-x)
    (defect : min r (r-x+y) ≤ rank+s) :
    min x y ≤ s := by omega

/-- From t candidate winners discard the union of near lists of
s+1 losers. At least s+1 winners remain to test the rectangle. -/
theorem trim (d s t erased : Nat) (size : t = (s+1)*d + s+1)
    (bound : erased ≤ (s+1)*d) : s+1 ≤ t-erased := by omega

/-- Count the labels not assigned to either high-confidence group. -/
theorem leftover (n r t exceptions high low : Nat)
    (a : r ≤ high+t+exceptions) (b : n-r ≤ low+t+exceptions) :
    n-(high+low) ≤ 2*(t+exceptions) := by omega

/-- In a list of disjoint correction sets place one redundant new
element of each set first. The corresponding circuit minus that
element is contained in the base and the suffix of the list. -/
def extend (base : Mask α) (xs : List α) : Mask α := fun x => base x ∨ x ∈ xs

theorem rankBill (M : Rank α) (base mark : Mask α) (xs : List α)
    (cert : ∀ x tail, (∃ pre, xs = pre ++ x::tail) → mark x →
      ∃ S, Sub S (extend base tail) ∧ M.r (add x S) = M.r S) :
    M.r (extend base xs) + count mark xs ≤ M.r base + xs.length := by
  induction xs with
  | nil =>
    rw [show extend base [] = base by funext i; simp [extend]]
    simp [count]
  | cons x xs ih =>
    have subcert : ∀ y tail, (∃ pre, xs = pre ++ y::tail) → mark y →
        ∃ S, Sub S (extend base tail) ∧ M.r (add y S) = M.r S := by
      intro y tail a
      obtain ⟨pre,rfl⟩ := a
      exact cert y tail ⟨x::pre,rfl⟩
    have bound := ih subcert
    rw [show extend base (x::xs) = add x (extend base xs) by
      funext i; simp only [extend,add,List.mem_cons]; grind]
    simp only [count,List.map_cons,List.sum_cons,List.length_cons] at bound ⊢
    split
    · rename_i h
      obtain ⟨S,sub,flat⟩ := cert x xs ⟨[],rfl⟩ h
      have := M.diminish x S (extend base xs) sub
      omega
    · have := M.step x (extend base xs)
      omega

theorem contradictionOfDefect (M : Rank α) (base mark : Mask α) (xs : List α)
    (s : Nat)
    (cert : ∀ x tail, (∃ pre, xs = pre ++ x::tail) → mark x →
      ∃ S, Sub S (extend base tail) ∧ M.r (add x S) = M.r S)
    (many : s < count mark xs)
    (defect : M.r base + xs.length ≤ M.r (extend base xs) + s) : False := by
  have := rankBill M base mark xs cert
  omega

/-- Conditioning on a fresh error reduces the remaining budget by one. -/
theorem conditionStep (before after : Nat) (err : α → Prop)
    (x : α) (xs : List α) (yes : err x)
    (budget : count err (x::xs) ≤ before) (eq : before = after+1) :
    count err xs ≤ after := by
  simp [count,yes] at budget ⊢
  omega
end
end LinearMatroid.DenseProbe
