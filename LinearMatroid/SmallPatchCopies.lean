import LinearMatroid.CutCopies

/-! Rank and counting lemmas for simultaneous cut copies after patch closure. -/
namespace LinearMatroid.SmallPatchCopies

def liftRank (d size rank : Nat) := min size (rank+d)

/-- An independent set in the original rank remains independent. Even
a dependent set is free while its nullity is at most d. -/
theorem free (d size rank : Nat) (h : size ≤ rank+d) :
    liftRank d size rank = size := by unfold liftRank; omega

/-- Hall's counting step for assigning disjoint blocks to requests.
Each requested slot has b private witnesses, each block holds at most b. -/
theorem slots (b requests blocks witnesses : Nat) (pos : 0 < b)
    (lower : b*requests ≤ witnesses) (upper : witnesses ≤ b*blocks) :
    requests ≤ blocks :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans lower upper) pos

/-- Each side either has d spare labels or leaves a spanning complement. -/
theorem connectivity (d D x y u v : Nat)
    (big : D+2*d ≤ x+y) (xs : d ≤ x) (ys : d ≤ y)
    (cover : D ≤ u+v) (lx : u+d ≤ x ∨ v = D) (ly : v+d ≤ y ∨ u = D) :
    D+2*d ≤ liftRank d x u + liftRank d y v := by
  unfold liftRank
  omega

/-- A full cut needs both shores to hit every anchor class. -/
theorem spanning (d D x y u v : Nat) (left : u ≤ D) (right : v ≤ D)
    (full : liftRank d x u + liftRank d y v = 2*(D+d)) :
    u = D ∧ v = D := by unfold liftRank at full; omega

/-- A core label has zero increment over the outside even after
putting back any subset of the other patch labels. -/
theorem loopOver (d size rank : Nat) (room : rank+d ≤ size) :
    liftRank d (size+1) rank = liftRank d size rank := by
  unfold liftRank; omega

/-- A patch with an outside reserve can only contract labels independent
over the core. Such contractions leave the elongation parameter unchanged. -/
theorem contract (d size rank k : Nat) :
    liftRank d (size+k) (rank+k) - liftRank d k k = liftRank d size rank := by
  unfold liftRank; omega

/-- Traces retain all group cuts despite arbitrary losses of anchor classes. -/
theorem trace (d a b u v r x y : Nat)
    (cover : r ≤ u+v) (xs : a+u+d ≤ x) (ys : b+v+d ≤ y) :
    liftRank d x (a+u) + liftRank d y (b+v) - liftRank d (x+y) (a+b+r) =
    u+v-r+d := by unfold liftRank; omega

/-- Removing a patch cannot exhaust a populated core group. -/
theorem reserve (d b copies removed : Nat) (room : d+1+b ≤ copies)
    (small : removed ≤ b) : d+1 ≤ copies-removed := by omega

/-- Contracting d copies of a core loop restores the prescribed rank. -/
theorem recover (d size rank : Nat) (h : rank ≤ size) :
    liftRank d (size+d) rank - liftRank d d 0 = rank := by
  unfold liftRank; omega

end LinearMatroid.SmallPatchCopies
