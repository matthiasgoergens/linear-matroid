import LinearMatroid.DiagonalRepair

/-! Elongate by d, then truncate at the original total rank D. -/
namespace LinearMatroid.CutCopies

def cap (D d size rank : Nat) := min D (min size (rank+d))

/-- Diminishing returns survives both operations. -/
theorem diminishing (D d a b u v i j : Nat)
    (mono : u ≤ v) (nullity : a+v ≤ b+u) (small : i ≤ 1) (dec : j ≤ i) :
    cap D d (b+1) (v+j) + cap D d a u ≤
    cap D d (a+1) (u+i) + cap D d b v := by
  unfold cap
  omega

/-- With both sets of size at least d, connectivity is at least d. -/
theorem connected (D d a b u v : Nat)
    (large : d ≤ D) (left : d ≤ a) (right : d ≤ b)
    (room : D+d ≤ a+b) (ra : u ≤ a) (rb : v ≤ b) (cover : D ≤ u+v) :
    D+d ≤ cap D d a u + cap D d b v := by
  unfold cap
  omega

/-- Omitting an anchor group prevents a shore from spanning. -/
theorem missing (D d g size rank : Nat) (gap : d < g) (loss : rank+g ≤ D) :
    cap D d size rank < D := by
  unfold cap
  omega

/-- Local reversed-dual greedy omits only g-d labels from a block. -/
theorem pool (D d g outside block : Nat) (gap : d < g) (enough : g ≤ D)
    (large : D-g+d ≤ outside) (room : g ≤ block) :
    block + cap D d outside (D-g) - D = block - (g-d) := by
  unfold cap
  omega

/-- The first g-d anchors all raise rank over the rest of the shore
outside this block. Thus primal contraction greedy accepts them. -/
theorem cheap (D d g size loss : Nat) (small : loss ≤ g-d) (gap : d ≤ g)
    (enough : g ≤ D) (large : D ≤ size) :
    cap D d (size+loss) (D-g+loss) = cap D d size (D-g) + loss := by
  unfold cap
  omega

/-- A prefix with at most d excess labels and size at most D is free. -/
theorem prefixFree (D d size rank : Nat) (small : size ≤ D)
    (excess : size ≤ rank+d) : cap D d size rank = size := by
  unfold cap
  omega

/-- A core cut has the same value in every sufficiently populated copy.
a and b are the two anchor rank sums, u and v the two core ranks. -/
theorem copied (a b u v r d x y : Nat)
    (left : d ≤ a) (right : d ≤ b) (ru : u ≤ r) (rv : v ≤ r)
    (cover : r ≤ u+v) (xs : a+u+d ≤ x) (ys : b+v+d ≤ y) :
    let D := a+b+r
    cap D d x (a+u) + cap D d y (b+v) - cap D d (x+y) D =
    (u+v-r) + 2*d := by
  unfold cap
  omega

/-- Contract g+d anchors from one group and discard the other anchors. -/
theorem restore (D g d r size rank : Nat) (room : g+d+r ≤ D)
    (small : rank ≤ size) (mono : rank ≤ r) :
    cap D d (g+d+size) (g+rank) - cap D d (g+d) g = rank := by
  unfold cap
  omega

end LinearMatroid.CutCopies
