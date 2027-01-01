# Maximal overlap can hide an arbitrary instance

[Stable partners](STABLE_PARTNERS.md) solves two disjoint bases in
expected linear comparisons when the average complementary overlap
is small enough. At the opposite extreme one might try selection.
Here the **pointwise maximum** overlap, even in both orientations,
is consistent with an arbitrary matroid optimisation problem.

There is a useful positive result too. [Bracketing the actual
cutoff](CUT_WINDOW.md) uses rank tests on the two price orders.
These tests can locate the part missed by random probes.

## Statement

Take disjoint bases B and C of size q, forming the ground set.
Call B old. For S ⊆ C let W(S) be the minimum basis on B after
contracting C − S. Use strict prices. Universal expected linear
comparison complexity is equivalent to the same bound under all
the following promises, for q = 32r with r a positive integer.

* For **every** S, the overlap of W(S) and W(C − S) is
  min(|S|, q−|S|). The smaller list is contained in the larger.
* W(S) consists of the first |S| old labels unless the number of
  contracted labels lies strictly between 2r and 4r.
* The same overlap promise holds with the bases exchanged. In
  that orientation the only possible exceptions to selection
  have **release size** strictly between 2r and 4r.
* For each orientation, with probability at least 1−2⁻ʳ over a
  uniform random permutation of the incoming labels, selection
  is correct on **every prefix at once**. The same conclusions
  hold on the reversed dual with the exceptional sizes reflected.
* Every set of at most 31r labels is independent and every set
  of at least 33r labels spans.

The exceptional interval can occupy an arbitrarily small fixed
fraction of the rank by increasing 32. The reduction preserves
linear bounds with constants depending on this fixed fraction.
This gives no superlinear lower bound. It says a strategy for the
large-overlap case alone would already solve the general problem.

## Construction

Start with any matroid M on two disjoint bases A,D of size r.
This target suffices by the [two-basis reduction](PARTIAL_STEP.md).
Use the [free padding](../lower-bounds/SHUFFLE_BARRIER.md#hiding-the-direct-sum-in-a-highly-connected-matroid)
of the [uniform window](../rivals/UNIFORM_WINDOW.md). Add 31r free
coextensions H, then 31r free extensions Z. For every X the rank is

    min(32r, |X|, 31r + a + z),
    a = rank_M(X ∩ (A ∪ D)),   z = |X ∩ Z|.

In particular a size-q set is a basis exactly when a+z ≥ r.
The last promise follows from |X| ≤ 31r + 2a + z. Put H first,
the unknown original order next and Z last. The answer consists
of H and the original answer by the displayed formula. Simulating
a comparison costs at most one original comparison.

The key is the **asymmetric allocation** of padding to the bases.
Each line lists its own labels in price order.

    B = 29r from H,  A,  2r from Z
    C =  2r from H,  D, 29r from Z

Both are bases. No knowledge of how A interleaves with D is needed.
A projection agrees with selection iff its forced incoming labels
together with the prescribed old prefix form a basis.

With B old let t be the number of forced C labels. If t ≤ 2r
the B prefix includes A. If t ≥ 4r at least r forced labels
are in Z. With C old let t be the length of its selected prefix.
If t ≤ 2r the forced B labels contain at least r members of A
and Z combined, since only t of B are absent. If t ≥ 4r the
C prefix alone contains r members of Z. This proves the two
exceptional intervals.

In particular every half release gives exactly the same old half.
By nesting, the answer on any smaller release lies inside this
fixed half and any larger release contains it. This proves maximum
overlap even on cuts touching an exception. In the reversed dual,
complementing the basis gives W*(S) = B − W(C − S) with B old,
so the same argument applies.

## Why a whole random chain usually misses the exception

With B old, look at the last 2r labels of a random ordering of C.
If at least r belong to Z, every possibly exceptional contraction
on this chain already has z ≥ r. Failure requires at least r of
these positions to lie among the 3r non-Z labels. A union bound
over position sets gives probability at most

    binom(2r,r) (3/32)^r ≤ (3/8)^r.

With C old, look at the first 4r labels of the random ordering of
B. Unless at least r of its 2r extension labels are released there,
every potentially exceptional contraction retains at least r of them.
The probability of this event is at most

    binom(2r,r) (4/32)^r ≤ (1/2)^r.

Neither argument needs independence along the path. On two random
paths the simultaneous conclusion follows by adding the bounds.

## The actual cutoff can still be wrong

Take the original core to be r parallel pairs with one member on
each side, for even r. Put both members of the first r/2 pairs
before all the others. Selecting the cheapest q padded labels
misses r/2 winners. This example witnesses failure of the rule.
The reduction above works for every core, with no assumption on
its optimum.

The whole cheapest q-set contains between 29r and 30r members of B.
At B-prefix lengths 28r and 30r the complementary C prefixes give
bases by the construction. Hence the bracket algorithm reduces to
a window of size 4r containing the original core. Even without
solving anything locally this identifies why average overlap alone
is insufficient.

[Lean](../../LinearMatroid/CutWindow.lean) checks the two exceptional
interval calculations from the padded rank formula. The allocation,
path estimates and reduction are written arguments.
