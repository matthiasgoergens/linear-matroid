# Layouts that never quite fill a prefix

[Shared cells](SHARED_CELLS.md) improve the endpoint charge on persistent disagreements using a symmetric rank formula.

The [hidden grid](HIDDEN_GRID.md) uses a layout and a price order
with a common basis filling certain prefixes of both. We can now
allow **every interior layout prefix to miss rank**. The comparison
algorithm is still just sorting small blocks and running greedy,
followed by the record projection.

## A sufficient target

Use the constants δ, ρ, p, ε of the [two-order test](HIDDEN_GRID.md).
After expected O(n) comparisons, give a layout. With probability
at least ρ there should be some basis B such that

* B fills actual price prefixes at δn distinct positive ranks, and
* except at εn layout positions, the prefix X satisfies
  r(X) − |X ∩ B| ≤ h for some fixed constant h.

The layout may be a posterior draw. The basis, the prefixes and
the exceptions are hidden. This suffices for universal expected
linear comparisons if achievable on every prior of rank at least
n/5. Conversely an exact solver can put its answer first.

For a separation on a given layout, take m disjoint parallel pairs.
Put the dear member of the first pair first in the layout and its
cheap mate last. Put every other pair consecutively, cheap first.
In actual prices let that cheap mate come first and the dear member
last. The true basis misses every interior layout prefix by exactly
one. Any basis filling even one positive rank strictly below m in
price order must take the cheap mate. It cannot fill **any** interior
layout prefix. The entire layout has diameter m. Thus the previous
hidden partition condition fails for large m even though h = 1 works
here. This separates layout promises, without claiming difficult inputs.

## A bound using just the right endpoints

Fix the promised chain of price prefixes, including the empty and
full sets. Let N be the direct sum of their slices in M, so its
bases are exactly the M-bases filling the chain. Define

    d(X) = r_M(X) − r_N(X).

This is the least deficit at X among all such bases. Indeed an
N-independent set of size r_N(X) in X extends to an N-basis.
One basis achieves these minima at all layout prefixes simultaneously
by greedy in N in layout order.

Choose any grid of layout boundaries. Sort each cell by actual price
and concatenate the cells in layout order. Call greedy in that order
on M and N respectively A and Y. Only A is computed. Then

    r − r_N(A) ≤ |A − Y| ≤ Σ_cells min(cell length, d(exit)).     (1)

Here exit denotes the whole layout prefix through the cell. The
first inequality holds because A ∩ Y is independent in N. For a
cell with entry C and exit U the local answers are exactly the free
answers after contracting C and deleting outside U, using true prices
inside. Apply the [one-sided release bound](../rivals/RELEASE_GAP.md)
to this pair. There are at most d(U) M-only winners. In particular
we never pay for the entry in (1). This comparison uses the same N
for all cells, however many price cuts were selected in hindsight.

For a random offset grid of spacing L, each interior position is
an exit with probability 1/L and the final exit costs zero. Thus
conditional on the order and chosen chain,

    E[r − r_N(A)] ≤ Σ_interior X min(1, d(X)/L).                 (2)

Take integer L ≥ max(1,h/ε). On the promised event the sum is at
most 2εn. The payment argument in [Hidden Grid](HIDDEN_GRID.md#paying-for-the-unknown-success-event)
now applies unchanged. In particular one runs the projection even
on failure. There is no multiscale search in this special case.

## Skipping a long stretch

Equation (1) can count a large persistent defect many times.
For any run of consecutive cells with entry C, exit U, put
S = U − C and let H be the interval minor (M/C)|S. Charge the run

    d(U) + r_H(S − A).                                          (3)

The second term is at most the basis diameter of H. Extend a
maximum independent subset of S − A to a basis of H and compare
with A ∩ S, itself a basis. The charge can therefore also use
the smaller of the rank and corank of H.

**Proof.** Y ∩ U is M-independent of size r_N(U) since Y fills
every grid prefix in N. Write I = A ∩ Y ∩ S and J = (Y ∩ S) − A.
Then

    r_N(U) ≤ r_M(C ∪ J) + |I|.
    |(A − Y) ∩ S| = r_M(U) − r_M(C) − |I| ≤ d(U) + r_H(J).

This proves (3), even with r_H(J) instead of r_H(S − A).
It needs no bound on how many times the two scans diverged inside
the run. Only independence and the two exit counts matter.

Use (1) on single cells and (3) on disjoint longer runs. Minimise
the sum over all segmentations **after** the grid coins. Equivalently
find a shortest path through the grid endpoints with these charges.
If the expected minimum on successful inputs is at most 2εn, the same
decision reduction works. The proof can choose a different segmentation
for every offset. No comparisons are spent computing the path.

## Combining the two tests

One can also skip intervals with endpoints off the grid. Take a
hidden decomposition of the layout into gaps, with arbitrary boundary
deficits. First insert the two ends of every gap of length g ≥ L.
This changes the computed M-basis by at most 2L exchanges per such
gap, since the adjacent grid cells have size at most L. Apply (3)
on each such gap in the refined grid. On all remaining cells use (1).
This charges the following.

* Each long gap costs 2L plus its diameter plus d at its right end.
* Grid exits outside those gaps cost their actual d, capped at L.
  A newly inserted left end adjoining a short gap also costs its d.

An exit is charged once. For the old hidden-grid promise all inserted
ends have zero d. At an interior position in a short gap, d is at
most the gap length by comparison with the common basis. Hence that
gap costs at most g²/L in expectation. Averaging over the same dyadic
scales recovers the earlier diameter theorem. Alternatively the
single-scale test (2) can succeed with no zero deficits at all.

## Where the bound loses information

A high plateau can be expensive in (2) and also have large interval
diameter. For example put the dear members of k parallel pairs at
the start and their cheap mates at the end, surrounding many intact
pairs. For the full price chain the deficit stays at least k throughout
the middle. Sorting a small cell leaves each intact pair correct if
it was already cheap first. The true loss is only k when the grid
never joins the two ends. The missing ingredient is a way to distinguish
old disagreements carried through the middle from new ones there.

[Lean](../../LinearMatroid/GridDefect.lean) checks the rank argument
for skipping given the endpoint counts, the directional refinement
arithmetic and summation. The two-slice identity is in
[ReleaseGap](../../LinearMatroid/ReleaseGap.lean). The identification
of these counts with the scans, induction over price slices and
decision theorem are written arguments. The [finite test](../../scripts/check_grid_defect.py)
enumerates every price partition and every layout grid for each
seeded instance, checks every consecutive run and evaluates the
shortest path. It uses direct optimisation over bases.
