import LinearMatroid.Cover

/-! The old and new key of an occurrence are original positions of pack
maxima. The strict scan orders also record the internal tie order. -/
namespace LinearMatroid.DelayPacks
variable {α : Type}
abbrev Rel (α : Type) := α → α → Prop

structure Stage (α : Type) where
  block : α → Nat
  oldKey : α → Nat
  newKey : α → Nat
  fine : Rel α
  coarse : Rel α
  delay : ∀ x, oldKey x ≤ newKey x
  strict : ∀ x y, oldKey x < oldKey y → fine x y
  weak : ∀ x y, coarse x y → newKey x ≤ newKey y
  localOrder : ∀ x y, block x = block y → coarse x y → fine x y
  separate : ∀ z y, block z = block y → newKey z < newKey y → newKey z < oldKey y

def Fresh (s : Stage α) (E : Rel α) (live : Mask α) (x y : α) :=
  live y ∧ E x y ∧ s.block x ≠ s.block y ∧
    ¬∃ z, live z ∧ E x z ∧ s.block z = s.block y ∧ s.newKey z < s.newKey y

def keep (s : Stage α) (E : Rel α) (live : Mask α) : Mask α :=
  fun y => live y ∧ ¬∃ x z, Fresh s E live x z ∧
    s.block z = s.block y ∧ s.newKey z = s.newKey y

def Safe (E before : Rel α) (live : Mask α) :=
  ∀ x y, E x y → live y → before x y

/-- An earlier pack has a witness for every incoming arc to a retained
target. It need only have been live before this stage. -/
theorem reverseStep (s : Stage α) (E : Rel α) (live : Mask α)
    (ok : Safe E s.coarse live) : Safe E s.fine (keep s E live) := by
  intro x y e h
  by_cases b : s.block x = s.block y
  · exact s.localOrder x y b (ok x y e h.1)
  have earlier : ∃ z, live z ∧ E x z ∧ s.block z = s.block y ∧ s.newKey z < s.newKey y :=
    Classical.byContradiction fun no => h.2 ⟨x,y,⟨h.1,e,b,no⟩,rfl,rfl⟩
  obtain ⟨z,l,g,a,p⟩ := earlier
  exact s.strict x y (Nat.lt_of_le_of_lt
    (Nat.le_trans (s.delay x) (s.weak x z (ok x z g l))) (s.separate z y a p))

/-- Choose one witnessing edge from each charged pack in increasing order.
This supplies the missing triangle of the exchange matrix. -/
theorem triangle (s : Stage α) (E : Rel α) (live : Mask α)
    (n : Nat) (x y : Fin n → α)
    (fresh : ∀ i, Fresh s E live (x i) (y i))
    (ordered : ∀ i j, i < j → s.block (y i) = s.block (y j) ∧
      s.newKey (y i) < s.newKey (y j)) :
    (∀ i, E (x i) (y i)) ∧ (∀ i j, i < j → ¬E (x j) (y i)) := by
  refine ⟨fun i => (fresh i).2.1,?_⟩
  intro i j h e
  exact (fresh j).2.2.2 ⟨y i,(fresh i).1,e,ordered i j h⟩

/-- Reverse the entire history without changing the exchange graph. -/
inductive Replay (E : Rel α) : Rel α → Mask α → Rel α → Mask α → Prop where
  | empty (r : Rel α) (a : Mask α) : Replay E r a r a
  | step {r a b} (s : Stage α) (prior : Replay E r a s.coarse b) :
      Replay E r a s.fine (keep s E b)

theorem replay {E r t : Rel α} {a b : Mask α} (h : Replay E r a t b)
    (ok : Safe E r a) : Safe E t b := by
  induction h with
  | empty => exact ok
  | step s _ ih => exact reverseStep s _ _ ih

/-- If the incoming exchange neighbours span each target, every survivor
fails the true greedy test. -/
theorem reject (M : Rank α) (E before : Rel α) (live : Mask α)
    (ok : Safe E before live)
    (span : ∀ y, live y → M.r (add y (fun x => E x y)) ≤ M.r (fun x => E x y))
    (y : α) (hy : live y) :
    M.r (add y (fun x => before x y)) ≤ M.r (fun x => before x y) := by
  apply Nat.le_of_not_lt
  intro win
  exact Nat.not_lt_of_ge (span y hy) (Rank.smaller (fun x e => ok x y e hy) win)

end LinearMatroid.DelayPacks

namespace LinearMatroid.DelayPacks

/-- On a paired slice, rank relative to the preceding prefix is m on
either side and on the union. Only two oscillation inequalities are
needed to force connectivity in the comparison matroid. -/
theorem perturb (base m j0 jA jB jAB d : Nat)
    (left : base + m + j0 ≤ base + jA + d)
    (right : base + m + jAB ≤ base + m + jB + d) :
    j0 + jAB + m ≤ jA + jB + 2*d := by omega

theorem slicePositive (base m j0 jA jB jAB d : Nat)
    (left : base + m + j0 ≤ base + jA + d)
    (right : base + m + jAB ≤ base + m + jB + d)
    (long : 2*d < m) : j0 + jAB < jA + jB := by
  have := perturb base m j0 jA jB jAB d left right
  omega

/-- Multiply the pack recurrence by the current capacity. -/
theorem volume (before after blocks q : Nat)
    (pairs : 2*after ≤ before+blocks) :
    (q*2)*after ≤ q*before + q*blocks := by
  rw [Nat.mul_assoc, ← Nat.mul_add]
  exact Nat.mul_le_mul_left q pairs

theorem progress (n r lost retained : Nat) (oriented : 2*r ≤ n)
    (account : n ≤ r + lost + retained) (bound : 4*lost ≤ n) :
    4*(n-retained) ≤ 3*n := by omega

end LinearMatroid.DelayPacks

namespace LinearMatroid.DelayPacks

/-- Contract a shortest circuit supplied by a largest parallel class of
the dual rank-two minor. Both sides still span the remaining rank. -/
theorem lineStep (q r nonloops largest rest : Nat)
    (size : nonloops ≤ r+2)
    (classes : nonloops ≤ (q+1)*largest)
    (circuit : rest + (nonloops-largest) = r+1) :
    r+2 ≤ (q+1)*(rest+1) := by
  have h : nonloops ≤ (q+1)*(nonloops-(nonloops-largest)) := by
    by_cases a : largest ≤ nonloops
    · rwa [show nonloops-(nonloops-largest) = largest by omega]
    · rw [show nonloops-(nonloops-largest) = nonloops by omega, Nat.succ_mul]
      omega
  have e : rest+1 = (nonloops-(nonloops-largest))+(r+2-nonloops) := by omega
  rw [e,Nat.mul_add,Nat.succ_mul q (r+2-nonloops)]
  omega

theorem lineBound (q r rest p : Nat)
    (shrink : r+2 ≤ (q+1)*(rest+1))
    (tail : rest+1 ≤ (q+1)^p) :
    r+1 ≤ (q+1)^(p+1) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_trans (by omega : r+1 ≤ (q+1)*(rest+1)) (Nat.mul_le_mul_left _ tail)

end LinearMatroid.DelayPacks
