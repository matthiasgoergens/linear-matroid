# Pay for a mark or restart there

[Move the prerequisites of a mark first](PARALLEL_SPAN.md) charges
the minimum basis weight of the auxiliary matroid for dependency
depths. A long chain can cost nothing once its rank is covered.

Here is a way to combine [span tests](MARK_SPAN.md), [promotion
batches](BATCH_CELLS.md) and [restarting](RESTART.md). In particular
it handles the entire **loopless rank-one** case of the auxiliary
matroid, including the example where the span rule gave zero pairs.

Use the same [reduction](RESTART.md#the-objects-used-in-the-test)
after deleting k exceptional labels from two reversed exchange
graphs. We want disjoint inversion pairs inside intersections of
the surviving components (rows at the first basis, columns at the
second). On X ∪ Y we have two matroids A,B. A takes X under P, both
take Y under Q, and |X| = |Y| = n ≥ d−k where d was the original
number of pairs. Both scans are contained in the scan of the ordinary
restriction R on any common order. Write N = R/Y on X, of rank w ≤ k.

## The rule

Mark the X winners of R in Q, equivalently the greedy basis of N.
Start a counter j at zero. Increment it at the beginning of each
maximal run of Y labels in Q. At each mark choose one action.

* Pay 4j and keep the counter.
* Pay the excess of Y over X strictly before this mark and reset j to zero.

**At least n minus the total cost can be matched, for every sequence
of choices.** Optimise by dynamic programming on position and j.
This is a proof about a pair of orders. The computation is not
required of the comparison algorithm.

If N has rank one and no loops, the first X is the only mark and
just one Y run precedes it. Paying there gives at least n−4 pairs
regardless of subsequent alternations, component sizes or prefix
imbalance. More generally let j(x) count Y runs before x in Q.
Paying everywhere costs four times the minimum basis weight of
N for weights j(x), by greedy. Thus bounded average run index of
the marks suffices for O(k) loss. No limit is needed on runs after
the last mark.

## A finer bound for any starting order

Let T preserve every comparison common to P and Q. Charge one for
each X missing from the A optimum in T. For each Y run I in Q put

* U equal to the strict Q prefix before I,
* L equal to the X labels before the **last in T** of the members of I,
* b(I) = r_N((U ∩ X) ∪ L) − r_N(U ∩ X).

Then the number missed out of n is at most

    |X − greedy_A(T)| + Σ_I min(|I|, 4 b(I)).

The [span rule](MARK_SPAN.md) makes every b(I) zero. Here some
labels may move earlier even when they are not yet spanned. Each
run pays only for the rank added by the affected part of T.

### A local comparison of the two greedy scans

Keep U first in Q order. Move any subset of I next, and follow with
the remaining labels in T order. Up to and including the last tested
X in L, the labels seen all lie in V = U ∪ Y ∪ L. On that part of
the scan **after U** the A and B answers disagree on at most 2b(I)
labels in total.

Indeed the function r_R − r_A is nondecreasing by diminishing
returns for contractions. It is constant from U to U ∪ Y, because
adding the missing Y in Q order increases both ranks at each step.
From U ∪ Y to V it grows by exactly b(I), since Y spans in A.
Thus at most b(I) R winners in the tested portion are absent from
A. The same holds for B. This argument works for every choice of
the moved subset and for any stopping position within the stated
range. We can ignore arbitrarily many rank discrepancies later in T.

### Test an independent set

Take D ⊆ X and S ⊆ Y with no allowed pair between them. Sweep Q
by moving labels into the prefix and leaving the rest in T order.
Within each Y run move S first. Each promoted Y wins because the
preceding Q prefix is spanned by its Y members, and the run consists
of independent additional basis members. Moving an X into its Q
position has no effect. It is already spanned by the prefix in
both matroids. Each promotion of a Y can displace at most one X
in A and an X that loses never returns.

Consider the D labels displaced in A by promoting S ∩ I. Each such x
is after the run in Q and precedes at least one promoted label in T,
so belongs to L. Colour rows independently red or blue. From the
same U promote only the red part of S ∩ I.

* The A bit at x is a loss exactly when its row is red.
* The B bit at x is independent of its own row coin.

To see both assertions, each test order preserves every comparison
between X and Y common to P and Q. Moving part of the run before
the rest can change the relative order of two Y labels, which lie
on the same shore. Thus the
[zero crossing theorem](IMPROVING_CUTS.md) computes the two answers
inside rows and columns separately. The row sees exactly the same
predecessors of x as in full promotion or no promotion, according to
its coin. Any promoted y sharing both parts with x already precedes
x in T. Otherwise Q(y) < Q(x) and T(x) < T(y) imply P(x) < P(y),
giving a forbidden pair. So flipping the row coin cannot change the
column's predecessors of x.

Each displaced x therefore contributes half an expected disagreement.
The local bound gives at most 4b(I) such x, and |I| also suffices.
All D winners at the start must lose eventually. Promotions outside
S account for at most n−|S| of them. Hence

    |D| + |S| ≤ n + |X − greedy_A(T)| + Σ_I min(|I|, 4 b(I)).

Bipartite matching duality proves the finer bound.

## Accounting for the two choices

Make each reset mark a singleton in Q. Sort each intervening block
in P order to form T. By [protection of the original dots](RESTART.md#one-common-reordering),
an original X winner can be missing under T only if its dot interval
contains a reset mark. Each reset height counts all such intervals
at that position. One can also count their union.

For a Y run, L can extend at most to the end of its block. Its
additional N rank over the earlier Q prefix is therefore bounded by
the number of nonreset marks after the run in that block. Sum over
runs and count by mark instead. Every nonreset mark contributes at
most four times the number of runs since the last reset, as claimed.

## Why mix the choices?

Let n = 2m+1, numbering from 0. A has independent parallel pairs
xᵢ,yᵢ. B is the same except x₀ and x₂ₘ are loops. Realise them over
GF(2) with independent Y and extra coordinates h,j. Put x₀ = y₀+h,
x₂ₘ = y₂ₘ+j and otherwise xᵢ = yᵢ. Add two distinct labels parallel
to x₀ and x₂ₘ. The first fixing contracts h,j and the second contracts
the parallel copies. To get the original orders put the contracted
extras first and the other extras last in each corresponding order.

Use P listing X before Y and let Q consist of y₀ through yₘ₋₁,
then x₀ through xₘ₋₁, then alternating yᵢ,xᵢ for i = m through 2m.
The marks are x₀ and x₂ₘ. The actual loss on the reduced ground is
two. Paying everywhere gives 4(m+3), restarting everywhere gives
m+1, and paying at the first mark then restarting at the second
gives **five**. This compares the two accounting rules. The example
is easy to match directly.

## Scope

[BatchSpan.lean](../../LinearMatroid/BatchSpan.lean) proves the local
disagreement bound from rank dominance and the common optimum,
combines it with the [coin lemma](../../LinearMatroid/BatchCells.lean)
given the scan witnesses, and proves the double count and optimality
of the recurrence. The reduction, graph arguments and assembly via
matching duality are written proofs. [Executable checks](../../experiments/batch_span.py)
compare the bounds with maximum matching on 1,500 seeded binary
instances, trying all reset subsets and an additional common extension,
and check the mixed example through m = 32.

The rank-one conclusion needs the no-loop condition or another reason
the first nonloop comes early. A long alternating sequence of loops
can precede a high first mark. The bounds do not yet give O(k) loss
in general, and a robust matching theorem alone would still need to
be connected to an efficient comparison strategy.
