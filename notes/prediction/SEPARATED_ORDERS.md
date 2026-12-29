# One hidden row of a separated table

[The row identification bound](TABLE_CUTOFF.md) strengthens this to arbitrary partial guesses and a lower bound approaching the information needed to identify the entire row.

Here is a finite game that would decide the general expected comparison
question if we could settle it uniformly. There is no unknown probability
distribution to construct, no repeated orders and no need to return a
feasible answer. The table size is prescribed, almost down to the
number of leaves in the comparison tree.

Fix any constant δ in (0,1), say 0.01. For each positive integer L set

    D = Ln,       K = n² 2^D,       b = 2^L.

Take a known n-label matroid and a public table of K distinct permutations
of its labels. Hide a **uniform** row. A question names two labels and
learns which comes first in that row. After at most D questions guess
all n greedy membership bits. Score the mean number of mistakes, averaged
over rows. The table and the tree may be arbitrarily expensive to build.

Require the following separation between every two different rows.
Take any subset C on which one row is a shuffle of at most b subsequences
of the other, each allowed to run forwards or backwards. Require

    f(C) = |C| − r(C) + r(E) − r(E−C) ≤ δn.

These are the nullities of C in the matroid and its dual, added together.
In particular |C| ≤ (1+δ)n/2 since f(C) ≥ 2|C|−n. Small circuits
can violate the nullity test collectively even well below that size.

**Dichotomy.** Exactly one of the following holds.

* Exact Las Vegas optimisation costs expected O(n) comparisons on every
  input. For some L every allowed table then admits a deterministic
  depth-D tree with mean error at most n/100.
* For **each** L there are arbitrarily large n and allowed tables on
  which **every** depth-D tree has mean error greater than n/6.

Thus getting five sixths of the bits right on average for one fixed L
suffices. Conversely just forcing more than one percent errors for
unbounded L suffices to refute linearity. Either assertion concerns all
algorithms, including adaptive ones using the entire table. A uniformly
random table need not be hard.

## Proof

The first implication truncates the exact algorithm at 100 times its
mean bound and fixes coins by averaging. For the second suppose the
linear conjecture fails. Use the [local record](LOCAL_RECORD.md)
sequence with price a tending to zero and size n tending to infinity.
Two of its consequences on its prior π are enough.

1. Any tree of depth D guessing all memberships makes at least
   (0.1735 − aL)n expected mistakes by (1) there with zero residual.
2. Any O_L,δ(n) comparison procedure certifies only o(n) labels in
   expectation, even if allowed to know π.

**Clear away large neighbourhoods.** For an arbitrary centre order,
call a row close if some C as above has f(C) > δn. For *any* menu of
at most K³ centres, the union of their neighbourhoods has π-mass o(1),
uniformly in the menu.

Indeed expand each centre into all lists obtained by assigning labels
to b streams or omitting them, choosing directions, then interleaving
the streams. There are at most (b+1)^n 2^b b^n choices per centre.
The menu still has O_L(n) bits of index. Apply [deterministic bucket
recovery](../entropy/BUCKET_RETRY.md) with singleton buckets and retry
parameter at least 4/δ. It returns a certified sorted sequence A missing
at most δn/4 labels of any correct listed sequence. On a close row
some such sequence lists C. Each nullity is monotone and loses at most
one per deletion, so f(A) > δn/2.

Scanning A alone certifies |A|−r(A) losers by restriction. Scanning
after contracting its complement certifies r(E)−r(E−A) winners by
diminishing returns. Both scans are free and their reports disjoint.
This proves the menu claim by consequence 2. The scans always give
valid reports even when the row lies outside every neighbourhood.

Start with π. As long as some centre's neighbourhood has remaining
**unnormalised** mass at least K^(-3), remove that neighbourhood.
At most K³ centres are used. The menu claim shows we remove o(1)
mass altogether. Renormalise. Every neighbourhood now has probability
at most 2/K³ for sufficiently large n. Consequence 1 loses only o(n)
since the loss is bounded by n.

**Sample the table.** Take K independent rows from this remaining law.
The chance of any forbidden pair is at most K(K−1)/K³ by conditioning
on the first row of the pair. This also excludes duplicates since
f(E)=n. The relation is symmetric since reversing a stream is its own inverse.

Pad all trees to depth D. They have fewer than 2^D internal nodes
with at most n² possible questions and 2^D leaves with 2^n masks each.
So the log of the number of trees is O(n 2^D). For any fixed tree the
empirical mean error divided by n falls below its expectation by 0.003
with probability at most exp(−2 · 0.003² K) by bounded differences
for independent [0,1] variables. The union bound tends to zero since
K = n² 2^D. For large n the surviving lower bound exceeds 1/6.
In particular the winning table resists trees designed *after* reading
it. Randomising such a tree cannot improve its average.

## A concrete lower-bound target

For a row set S let u_x count the rows in S on which x wins. Start with

    e(S,0) = Σ_x min(u_x, |S|−u_x).

For d positive take the minimum of e(S,0) and, over all questions,
e(S₀,d−1)+e(S₁,d−1) on their two parts. This counts mistakes summed
over S by induction. A lower bound can use **any** smaller nonnegative
credits satisfying the leaf and split upper inequalities. It suffices
to get the root credit above Kn/100 for unbounded L. A positive proof
could instead show some sequence of splits drives e below Kn/6 for
one L. The recursion is finite for each table. There is no known
cutoff on n or L here.

Unlike the [shuffle test](SHUFFLED_LIST.md) this uses a single instance.
Unlike the [stopping game](STOP_GAME.md) it trades arbitrary real masses
for a fixed number of equally weighted rows, at the cost of slack in
the error threshold. The unresolved part is exploiting or preserving
correlations between the pair questions and the matroid answer.

[Lean](../../LinearMatroid/SeparatedOrders.lean) checks soundness and counts
for the two scans and the length inequality. The prior, menu and
probabilistic reduction above are written proofs.
