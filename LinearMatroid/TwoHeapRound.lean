import LinearMatroid.Cover

/-! One-sided rounding on a common expanded ground. -/
namespace LinearMatroid.TwoHeapRound
open Classical
noncomputable section
variable {α : Type}

theorem count {P Q : Mask α} (sub : Sub P Q) (xs : List α) :
    sizeOfMask P xs ≤ sizeOfMask Q xs := by
  unfold sizeOfMask
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := sub x
    simp only [tally]
    split <;> split <;> grind

/-- A survivor has at least p more expensive winners. -/
def down (W : Mask α) (p : Nat) (x : α) (dearer : List α) :=
  W x ∧ p ≤ sizeOfMask W dearer

/-- An existing winner or fewer than q cheaper losers. -/
def up (W : Mask α) (q : Nat) (x : α) (cheaper : List α) :=
  W x ∨ sizeOfMask (fun y => ¬ W y) cheaper < q

theorem demote {S W : Mask α} (sub : Sub S W) {p p' : Nat} (round : p ≤ p')
    (x : α) (dearer : List α) (h : down S p' x dearer) : down W p x dearer :=
  ⟨sub x h.1,Nat.le_trans round (Nat.le_trans h.2 (count sub dearer))⟩

theorem promote {S W : Mask α} (sub : Sub S W) {q q' : Nat} (round : q' ≤ q)
    (x : α) (cheaper : List α) (h : up S q' x cheaper) : up W q x cheaper := by
  rcases h with hx|hx
  · exact Or.inl (sub x hx)
  · have t := count (P := fun y => ¬ W y) (Q := fun y => ¬ S y)
      (fun y h h' => h (sub y h')) cheaper
    exact Or.inr (by omega)

/-- Raw move requests may exceed the available population. -/
theorem loss (s w n p q e : Nat) (gap : w ≤ s+e) :
    w-p ≤ (s-4*((p+3)/4)) + (e+3) ∧
    min n (w+q) ≤ min n (s+4*(q/4)) + (e+3) := by omega

/-- Every originally cheaper real label is in a group whose first
member is cheaper than the representative. -/
theorem representative (M : Rank α) (x : α) (P Q : Mask α)
    (pre : Sub P Q) (wins : M.r Q < M.r (add x Q)) :
    M.r P < M.r (add x P) := Rank.smaller pre wins

/-- A batch with j winning representatives gives at least 4j−3
true winners. -/
theorem marked (j k : Nat)
    (wins : ∀ i, i < j → 4*i+1 ≤ k) : 4*j ≤ k+3 := by
  cases j with
  | zero => omega
  | succ n => have := wins n (by omega); omega

theorem budget (n t chunks groups gates : Nat)
    (terminal : 1024*t ≤ n) (paths : 1024*chunks ≤ n+2048*t)
    (fresh : groups ≤ 2*t+4*chunks) (moves : gates ≤ 2*chunks) :
    1024*groups ≤ 14*n ∧ 1024*gates ≤ 6*n := by omega

theorem shrink (n r groups gates sample marked : Nat)
    (orient : n ≤ 2*r)
    (fresh : 1024*groups ≤ 14*n) (moves : 1024*gates ≤ 6*n)
    (padded : 4*sample ≤ n+3*groups)
    (loss : r ≤ marked+3*groups+3*gates) (valid : marked ≤ n) :
    6*(sample+(n-marked)) ≤ 5*n := by omega

end
end LinearMatroid.TwoHeapRound
