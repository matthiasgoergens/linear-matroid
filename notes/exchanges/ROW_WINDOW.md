# Testing entire rows in disjoint windows

[Rematching between greedy disagreements](RESTART.md) handles
arbitrary alternation when the average prefix imbalance at the
marked positions is bounded. A single mark can require changing
arbitrarily many partners.

Start with two orders P,Q, greedy bases G,H and d = |G−H|. Contract
common winners and delete common losers. Remove k labels Z from both
[reversed exchange graphs](DOT_CELLS.md). Call the remaining components
at G rows and those at H columns. We want disjoint inversions inside
row-column intersections, with paths avoiding Z.

**Window theorem.** Assign each row to one window in the Q order.
A window is a contiguous interval with a cut inside it. Its assigned
rows should have their H labels in the left part and their G labels
in the right part. Count e labels violating this, including labels
outside their assigned window. If the windows fall into c passes of
pairwise disjoint windows, we can match at least

    d − (1+4c)(k+e)

pairs. We may interchange the two orders. Windows can contain arbitrarily
many other rows' labels. Neither the size of a row nor the sizes of the
[recomputed components](REFIT.md) enter this bound.

For example, take a long succession of batches of arbitrary size, each
giving its H labels before its G labels. If the surviving rows stay in
their batches, the loss is at most 5k, independently of how many times
Q switches between G and H. The same holds for a constant number of
interleaved passes with the corresponding change of constant.

There is also a **local penalty**. If all rows fit in their windows
but a total of u G labels occur early and v H labels late, the loss
is at most

    (1+4c)k + 13u + 9v.

This can help when c is large. One can remove some errors globally
and pay for others locally. A sharper accounting charges only marks
in windows actually used.

## A common second basis

First add any globally charged labels to Z. The surviving rows refine
the old ones, so they inherit their window assignments. Write k for
the enlarged count until the end of the proof.

Use the [one-sided recomputation](REFIT.md). In A fix Z according to G.
Under P all surviving G labels win. Under Q at most |G ∩ Z| surviving
H labels are missing. Contract common winners and delete common losers
in A. In B fix Z according to H and make the *opposite* fixings on the
additional labels, keeping the original H choices. On the remaining
ground we have complementary sets X,Y of size n ≥ d−k each.

* In A, X wins under P and Y under Q. In B, Y wins under Q.
* The reversed A graph at X and reversed B graph at Y are induced
  from the originals. Keep the original surviving row and column names.
* In the ordinary restriction R to these 2n labels, every scan contains
  both corresponding greedy answers by diminishing returns. In Q mark
  the R winners outside Y. There are r(R)−n ≤ k marks.

For a window I write w(I) for its number of marks. After **any**
reordering within I, at most w(I) A winners inside I are missing in B.
Indeed the counts in I in R and B are unchanged by prefix ranks, and
the latter winners are included in the former. This is the
[fixed-mark argument](PAIR_BUDGET.md).

## Changing the outside basis

Let W be all labels of the rows assigned to I. In A contract
F = X outside W. On W this gives a direct sum of the individual
row minors **in the exact cut case**. Here and below a projection
means contraction of the specified outside basis labels and restriction
to W. Every row has equal X and Y counts, and its local bases are
its X and Y labels under P and Q. Indeed the [zero crossing
theorem](IMPROVING_CUTS.md) applies at X in both orders and the
local fundamental graphs are induced. For the direct sum assertion,
any exchange between selected rows would reverse because each
selected Y precedes each selected X. No such edge exists, so each
row is spanned by its own basis members and ranks add.

The key fact is that in the exact cut case we can replace F by
H₀ = Y outside W **without changing a single rank on W**. We give
a quantitative proof allowing u early X and v late Y in W, now local
to this window. Write s = |X ∩ W| = |Y ∩ W|. Let E be the whole
early prefix up to the cut, L = E outside W and K = L ∩ Y.
All ranks in this section are in A.

1. L is spanned by F plus the u early selected X. Indeed an early
   external Y cannot use a late selected X in its support since
   that would cross rows and reverse. Thus r(F ∪ L) ≤ r(F)+u.
2. The s−v early selected Y are independent over F by the local
   Q optimum on W. They remain independent over F ∪ L up to u
   losses. Since r(E) = |K|+s−v, diminishing returns gives
   r(L) ≤ |K|+u.
3. Each early selected Y is spanned by the s selected X together
   with L. Any external X neighbour must already be early.
   Hence r(K ∪ W) ≤ r(L ∪ W) ≤ |K|+s+u+v.

Compare a full scan of W over F with the same scan over K. Adding K
to F displaces at most u winners by step 1. Removing F afterwards
preserves the remaining winners. Moving from K to H₀ displaces at
most u+v more, by step 3 and the final rank s over H₀. Thus at most
**2u+v** F winners are absent over H₀. At zero error the two scans
coincide by equal size. Put any subset first to get rank equality.

## Testing a Hall obstruction

For the local penalty we need the row direct sum even when some
labels are misplaced. In the F projection the improving exchanges
under Q stay inside rows, but the full graph can now cross. We
charge a cover of those edges once per test.

Let D be the direct sum of the row minors for W. Under **any** order
on W its winners include at most u+v absent from the F projection.
Indeed the misplaced labels cover all cross-row exchanges at X in
that projection. Apply [improving cuts](IMPROVING_CUTS.md) with that
cover. This argument uses the reference X even though the next test
uses the basis Y.

Choose T among the late X and S among the early Y of W with no allowed
pair between them. In D contract all selected-row Y outside S and
scan T and S in P order. At least |T|+|S|−s members of T win. Before
the contraction, restricting to T and all selected-row Y preserves
all T winners. The contraction costs at most s−|S|.

Flip independent fair coins for **columns**. Keep just red T and
release just blue S, contracting all other Y in W. The expected
number of red T winners in D is at least (|T|+|S|−s)/4 by the
[shared coin argument](ROBUST_CELLS.md). First, with all T retained,
each losing S label stays a loser if blue, so in expectation at least
half the T wins remain. Within each row, any S in the same column
as a T label precedes it in P, since it precedes it in Q and there
is no allowed inversion. Thus a T win is independent of its own
column coin. Restricting to red T preserves those wins.

Implement the test by putting the contracted Y first, then red T and
blue S in P order, then all remaining labels of W. At most u+v red
wins are lost on passing to F and at most 2u+v more on replacing F
by H₀. Every remaining red winner wins in A in the following order
of I. Put all Y of I except blue S first, then red T and blue S in P
order, then the rest of I. The earlier Q prefix is spanned by its Y
labels and the test over H₀ had even more Y contracted.

In B every red candidate loses. Its Y support precedes it in Q,
so none lies beyond I. Blue members of that support precede it in
P as well, or they would join different columns by a reversed edge.
Hence the number of red wins in D is at most w(I)+3u+2v for every
colouring.

By bipartite matching duality, the late X and early Y admit at least
s−u−v−4(w(I)+3u+2v) disjoint allowed pairs. Indeed |T|+|S| is at
most s+4(w(I)+3u+2v) for every independent set, and the graph has
2s−u−v vertices. Add the losses over the assigned rows, using at
most k marks per pass and d−n ≤ k. This proves both bounds.

## Scope

[RowWindow.lean](../../LinearMatroid/RowWindow.lean) checks the rank
replacement, excess rank and transfer of winners from the rank
conditions above, and the window and pass arithmetic. The earlier
[coin](../../LinearMatroid/RobustCells.lean) and
[mark](../../LinearMatroid/PairBudget.lean) lemmas apply unchanged.
The graph reductions and assembly are written proofs.

The bound does not guarantee a cheap assignment of windows. Even
a single row can alternate many times. The test complements the
[component bound](REFIT.md), which instead needs control over the
total size of the recomputed components that cross old partitions.

[Binary checks](../../experiments/row_window.py) exercise the projection
step. The seeded run produced 612 nontrivial exact cuts and 848 noisy
cuts. It compared 18,664 subset ranks in small exact windows and
observed two noisy windows where a scan actually lost winners. These
checks do not test the full matching argument.
