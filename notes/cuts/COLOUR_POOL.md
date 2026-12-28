# One shortlist per block for adaptive local releases

[Sampling whole blocks](../sampling/BLOCK_SPONSOR.md) certifies membership for
every later block release containing the sample. Fair coins leave
at most four times the mean cut cost in expected unresolved labels.

Partition an arbitrary matroid with basis B into q nonempty blocks.
Call B the rows, and the other labels challengers. Prices have a
single strict order. For a block U consider **all** these questions.

* Release any subset of its rows, contracting all other rows of B.
* Offer all challengers outside U and any subset of those inside U.
* Find the minimum free basis.

There is a common preliminary calculation after which each U only
needs a **sorted list of at most |B ∩ U| external challengers**.
Replacing the external challengers by that list preserves the whole
answer, including identities. Later questions may be adaptive.
The total list length is at most the rank. We still have to solve
the local problems, which can involve comparisons with the lists.
If a block can withhold external challengers arbitrarily, the
guarantee no longer applies.

## Computing the lists

Number the blocks from zero. For each binary digit use both colours
in turn as the selected side A. Solve just this problem per side.

    Release the rows of A. Offer exactly the challengers outside A.

Collect all winning challengers in one pool, removing duplicates.
Let K be the sum of their counts **before** removing duplicates.
These are 2 ceil(log₂ q) fixed requests, with K total misses from
their row bases. [Joint count repair](../general/KEY_SEAL.md) costs expected
O(n + P(n) K) comparisons, P(n) = H log₂³(2H), H = 1 + log* n.
Sort the pool once. Including sorting, the cost is expected

    O(n + K log₂(2+n)).

No estimate of K is required. If desired, replace the first term
of the calculation by the best of the [uneven](../batches/LOCAL_CORE_BILL.md)
and [squared](../batches/BATCH_CORRECTION.md) bounds. Structural work is free.

**Why it works.** Suppose x outside U wins in one of the local
questions. Select a side containing U but missing x's block. Such
a digit exists. In the colour test we release at least as many
rows and offer a subset of the challengers, still including x.
The greedy predecessor set of x only shrinks, so x wins the test.
Consequently the pool covers all possible outside winners.

For each U scan the sorted pool outside U after contracting B − U,
without any internal labels. Keep the winners. They number at most
|B ∩ U|. Every original outside winner of every local question also
wins this scan, by the same predecessor argument. Thus the omitted
labels are all losers in each question, and deleting them together
preserves its unique optimum. Trimming uses zero further comparisons.
For q = 1 use the empty list.

This proof works for any directed separating family of cuts. In the
reversed dual the complementary side test returns precisely the rows
lost in the primal test, by complementary bases in the free minor.
Sorting these losses too gives both sets of lists at the same bound.

## Paying for the probes by movement

Now use consecutive blocks of a layout whose greedy basis is B.
For a test put back contracted rows in its answer G. Its area is

    F = Σ prefixes S (|S ∩ B| − |S ∩ G|).

Let D be the **largest area among the digit tests only**, zero for
no tests. In particular it is at most the maximum over arbitrary
[releases](../layouts/RELEASE_AREA.md). Then

    K = O(√(q D)).

Indeed pair the j-th row in layout order with the j-th member of G
after removing the common labels from both lists. Each pair moves
right since B fills every prefix to rank. Their distances sum to F.
Each crosses a colour boundary, since lost rows are selected and
new challengers unselected. Assign each to one boundary it crosses.
If c pairs use a boundary, their distances sum to at least c² by
distinctness at both ends. For a test with r boundaries this gives
at most √(r F) pairs by Cauchy–Schwarz.

Digit j counted from the least significant end changes at most
floor((q−1)/2^j) times. Summing the square roots over both sides
and all digits is geometric. In particular there is **no log q
multiplier**. The same calculation bounds the distinct pool even
if we never actually run the probes.

For example D = O(n) permits q up to n/log₂²(2+n) with linear
expected preprocessing. More generally qD = O(n²/log₂²(2+n))
suffices. The square root cannot generally be improved for the
pool size. Use q/2 disjoint pairs of adjacent blocks, each block
of size k, with k parallel pairs across each designated boundary,
all challengers cheaper. The low digit releases all qk/2 challengers
in one direction, of area qk²/2, and every challenger is needed.

## Consequence for a single basis

For each U compute the lower endpoint of [cut load](CUT_LOAD.md)
by offering its entire internal ground and its shortlist. Compute
the dual counterpart and complement internally for the upper
endpoint. These are ordinary solves of total size at most 3n
across both directions, since the list budgets sum to rank plus
corank. Each ground has size at most 2|U|. They certify all labels
except those between the two endpoints. Contract the certified
winners and delete the certified losers. One residual minor remains.

Thus one can replace the full external-list preprocessing in a
single level of that algorithm by the digit tests, even when many
blocks reuse the same winners. The same lists also serve descendants
inside U if they offer all challengers outside U, keeping any
additional challengers from U in their local problems. The argument
does **not** bound the residual size by K. The same external winner
may leave a different label undecided in each block. Nor does it
charge a whole adaptive hierarchy only once.

[Lean](../../LinearMatroid/ColourPool.lean) proves capture and simultaneous
coverage from the rank interface, plus the sum-of-squares step
given the boundary charges. The pairing and complexity arguments
are written proofs. The [test](../../scripts/check_colour_pool.py) checks all
internal choices on small binary and Vámos instances by direct scans.
