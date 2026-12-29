# How many winners may a candidate list miss?

A [release queue](RELEASE_QUEUES.md) gives a cutoff search when
the candidate list contains **every** projected greedy winner.
Here the list can have holes. Even a single hole can move the
ordinary full-rank cutoff past arbitrarily many losing rows. The fix
is to stop earlier.

**Rank band theorem.** Suppose we have the unseen uniform groups
of [row probes](ROW_PROBES.md) in both orientations. In each
group G of size g give a list D containing G and a budget k between
0 and g. If at most k winners of the projection M/(B − G) are
missing from D, then we can settle all but a consecutive band of
at most k rows of G. The algorithm needs no identities of the
missing winners. Bands in the reversed dual use the reversed order
and complementary membership.

Let L be the sum of list lengths, K the sum of budgets, and
H = 1 + log* n. After preparation, exact optimisation takes expected

    O(n log₂(2+L/n) + K H log₂(2H))

comparisons on the promise. In particular, linear total list length
and K = O(n / (H log₂(2H))) suffice **on the original instance**.
A second option replaces the last term with

    O(n log₂(2 + Σ_G k_G² / n)).

For example **one may miss ⌊√g⌋ projected winners per group**
with linear list length and still get expected linear comparisons.
Use either option separately on different groups if desired.
The proofs below include a method for constructing lists without
knowing any weights beyond those used to find the groups.

## The actual threshold condition

Write R for rank in the projection. Thus R(G) = g. Let P be the
strict price prefix before the first **globally losing** row of G,
or everything if none loses. All arguments are in one orientation.
The exact budget needed for a safe prefix is

    t = g − R(P ∩ D).

For any k ≥ t, find the first price at which D reaches rank g − k.
Take the empty prefix for target zero. Let Q be the whole price
prefix through that point. We need only its intersection with D.
Both the threshold and that intersection follow by median search
as in RELEASE_QUEUES, with the smaller rank target. The list spans
since it contains G.

* Q ends no later than P. Every row in Q wins.
* At most k projected winners occur after Q, since R(Q) ≥ g − k.
  Under the promise, every globally winning row wins in this
  projection and the winners in G form a prefix. Thus with
  m = |G ∩ Q|, rows 1 through m win and rows after m+k lose.

To check that the stated omission allowance suffices, all g projected
winners occur in P by the uniform group property. At least g − k
of them remain in the list, still independent. More generally let
a = g − R(P), and let d count winning rows of G hidden by contracting
B − G. If h projected winners are absent from D, then t ≤ a+h.
The same proof gives a safe prefix and at most k+d further winning
rows whenever k ≥ t. This last count is valid even for scattered
winners. Locating them within the next k+d rows uses the prefix
promise. For instance on arbitrary matroids one can use upper
bounds on a and d and the prefix promise in place of uniformity.

**Why truncation matters even under both uniform promises.** Take
g ≥ 2. On g−1 ordinary rows and g−1 ordinary outsiders use the
uniform matroid of rank g−1. Add a coloop row z, then freely extend
by one outsider x. In other words, a set with x is independent
exactly when removing x gives an independent set of size below g.
The price order is x, ordinary outsiders, ordinary rows, z.

In the primal, after x and j ordinary outsiders, the residual
on all rows is uniform of rank g−1−j. Indeed any set of at most
that many rows is independent with those outsiders. Once all
outsiders arrive every row is a loop. In the reversed dual put
x in its own group. The first dual arrival z is parallel to x
in the dual since {x,z} is a cocircuit. After contracting z in
the dual, x is a loop and the ordinary labels form a uniform
matroid of rank g−1, by dualising the deletion of z.

Omit just x from the primal list. The ordinary outsiders span
every ordinary row. The list reaches full rank only at z, making
the unadjusted cutoff misclassify **all g rows**. Stopping at
rank g−1 leaves just one row in doubt.

## Constructing lists with unweighted operations

Let U be all outsiders omitted from the list. The missing projected
winners are independent in U, so k = R(U) works under the original
promise. The following rule minimises list length for each such
budget. Enumerate all sets of at most k outsiders. Find one whose
projected closure contains the most outsiders. Omit all outsiders
in that closure and retain the others. Any allowable omission set
has a basis of at most k members with at least as large a closure.

In particular a group may see every outsider in its exchange graph,
yet all but a few can be omitted when they lie in a low-rank flat.
This is a sufficient condition checkable from unweighted ranks. It
does not require that the few exceptions are cheap. The choices of
budgets can be coordinated by unweighted search over their sums.

### Sharpening the band after seeing prices

A second algorithm places U in the projection **in advance** and
searches D for the first prefix Q with R(U ∪ (D ∩ Q)) = g. Again an
empty prefix is allowed. Since R(P) = g, this is a safe prefix too.
Measure

    b = g − R(Q) ≤ R(U ∪ Q) − R(Q) ≤ R(U).

Only the next b rows are in doubt. This can sharpen the rank
allowance without knowing the omitted winners. Even when R(U) is
large, the observed residual can be small. To measure it, batch a
single [active span](../batches/CELL_SPAN.md) per group with the
threshold key as target. Include the key itself after spanning its
strict prefix. Repeated targets cause no difficulty since the rank
on comparison cells is a sum of projected ranks. Empty cuts are
free. Total rank is at most n across both orientations.

More generally one can assume an upper bound a on the full-list
shortfall at P, search for rank g−a with U advanced and measure b
as above. Now b ≤ a+R(U) and at most b+d further rows can win.
Even the original truncated search can use the observed residual
to sharpen its bound. All measurements are for analysis or to
choose the remaining work. Neither procedure tests the input promise.

## Assembly and cost

For linear L run the median searches directly. For larger L apply
[marked cutoffs](../batches/MARKED_CUTOFF.md) marking every key
in each list. The strict-prefix test is whether the target has
**not yet** been reached. This includes the key that first reaches
it. Both the empty case and membership of the rows in Q follow
directly. Select the other end of each band by ordinary selection
on the rows.

With the first option contract and delete settled decisions and
apply the [general solver](../general/FUTURE_TREES.md) on the
remaining at most K labels. With the second option ask the exact
[projected row tests](ROW_PROBES.md) in all bands on the original
instance. These tests require d=0. Their cost
depends crucially on keeping the prefix information.

**Precontract the certificate.** In the truncated search the known
set S = D ∩ Q already has rank at least g−k. In the sharpened
search keep the spanning subset S of Q returned by the active span,
including the threshold key when present. Its rank is g−b. For
any remaining band row y we have S contained in its strict cheaper
prefix. Thus projecting further by S preserves its exact probe
answer. This contraction is local to the tests, even if S contains
global losers. The resulting probe rank is at most k (respectively
b). At most k tests of rank at most k cost just k² in the rank
sum. In particular many large groups can have wide bands. Across
groups we pay the logarithm of their **mean square width per input
label** as in the display above.

Alternatively, for just the bottleneck problem, find the projected
greedy basis after contracting S and take its last price, clipping
from below at the threshold of Q (an empty basis needs only that
threshold). This finds the first saturation at or after Q because
every later prefix already contains S. The
[batch bases theorem](../batches/BATCH_BASES.md) gives the same
square bound. When Q is safe and saturation preceded it, both
cutoffs give the same row answers under the uniform promise.

To mix options, probe the chosen bands before passing
the remaining ones to the general solver. With observed widths
one can use those in both costs. Check feasibility before forming
minors and verify the final basis, falling back on failure to
obtain an always correct algorithm. The guarantees concern the
comparison cost under the hypotheses.

[RankBand.lean](../../LinearMatroid/RankBand.lean) checks the
retained-rank bound, safety of early rows, the residual budget after
advancing outsiders, the bound on remaining projected winners,
the final interval arithmetic, preservation of later tests and the
square bound on probe ranks. The assembly and the algorithm for
finding lists are written proofs. [check_rank_band.py](../../scripts/check_rank_band.py)
tests every basis, order, nonempty group and outsider list through
four labels. There are 47,417 lists, 101,842 safe truncations and
47,417 advanced searches. It checks the general statements including
nonzero shortfalls and hidden winners.

[Keeping outsiders](OUTSIDER_SPAN.md) permits scattered rows in arbitrary
matroids and preserves the choice between contracting a competitor
and including it in a smaller optimisation problem.
