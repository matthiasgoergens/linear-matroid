# Perfect pairing after arbitrary comparisons

[Pairing after sorting disjoint lists](RIVAL_ENVELOPE.md) transfers unrestricted transport bounds to perfect matchings avoiding known comparisons, including O(√k) loss on k arbitrary chains.

Let U,V extend the known comparison order P. Their greedy minimum
bases B,C differ on X = B − C and Y = C − B, of size d > 0 each.
Write H = ⌈log₂(2d)⌉. There is a distribution on **perfect** matchings
from X to Y using only P-incomparable pairs with

    E #pairs split by A ≤ O(H³) s(A),
    s(A) = 2 rank(A) − |B ∩ A| − |C ∩ A|,

simultaneously for every P-ideal A. For a specified list of ideals
we can use the following smaller factors.

* For k laminar families use O(k H²).
* For just m ideals use O(m²), independent of d.
* For a chain the earlier [factor one](CHAIN_RIVALS.md) is better.

P can contain all agreements of the two orders. Then every pair
reverses. Either orientation in U is allowed. The pairs need not
be direct exchanges. The [binary example](UNIVERSAL_PAIRS.md#sharpness)
requires Ω(√H) for all ideals. The [partial bound](CORE_RIVALS.md)
attains that order for half coverage and loses a factor of order d
at full coverage. [Without comparison constraints](FULL_PAIRS.md)
the best bound here for perfect matchings is O(H^(3/2)).

The distribution is computable without weight comparisons, given
the unweighted matroid, P and two compatible bases. Witness orders
can be found by free search. Against any fixed true extension the
expected sum of positional gaps of these d comparisons is at most
O(H³) times the sum of s over its prefixes. This follows by adding
the inequalities. The theorem does not show that comparing the
partners identifies a positive fraction of the winners.

## A permanent split

Contract common winners and delete common losers. This preserves
the two greedy scans on the remaining labels and can only lower the
slack of every traced mask. Indeed the old bases extend the new
ones by the contracted set, and adding contracted elements outside
a mask raises its rank by at most their number. Thus we start with
complementary bases. We maintain disjoint minor problems, each with
two complementary bases given by the restricted orders. For a mask
its current slack is the sum over the live problems.

In one problem choose any ideal A of the restricted comparison order.
Promote A stably in both scans. In each scan old winners inside A
persist and old losers outside stay out, by diminishing returns.
The new winners gained inside A therefore win in both scans, and
the winners lost outside A lose in both. No label changes twice.
In each scan use [inversion matching](../exchanges/INVERSION_MATCH.md)
between its old and new answers to pair these losses and gains.
These are disjoint opposite-shore pairs. All comparisons are unknown
since both scans before and after promotion extend the restricted P.

**Keep those pairs permanently.** Their number is exactly the
current slack of A, since each promoted scan fills A to rank.
Recurse in the restriction to A and the contraction by A on the
outside, first contracting the common gains in the former and
deleting the common losses in the latter. The remaining winners
are exactly the original ones on each shore. In particular every
pair chosen later is still between the original X,Y.

For a second mask T the sum of child slacks satisfies

    s_new(T) ≤ s_old(T) + |losses ∩ T| − |gains ∩ T|.           (1)

Indeed the ranks of its two traces before fixing sum to at most
rank(T), by submodularity. Fixing common winners and losers cannot
increase the deficits measured against the promoted scans. Before
fixing, gains count twice instead of once, losses zero instead of
once. More precisely the right side saves an additional twice the
submodularity gap rank(T)+rank(A)−rank(T ∩ A)−rank(T ∪ A).

## Split a whole list at the original price

For a multiset of ideals we can permanently pair at most the sum
of their current slacks and leave only problems of identical list
membership. This is the [zeros-first](../cuts/ZERO_FIRST.md)
argument with pairs removed along the way.

First split on all superlevel sets of the number of memberships.
They are ideals. Each pair goes from a lower to a strictly higher
count. Summing (1) over the list shows that each such pair reduces
the budget by at least one.

Within a count layer comparable labels have identical membership
bits, since the masks are ideals. Split on the **complement** of a
remaining mask T, which is now also an ideal. The total correction
in (1) is zero, because membership counts are equal. For T itself
the submodularity gap is the connectivity

    λ = rank(T) + rank(E − T) − rank(E)

in the current problem. Thus we save at least 2λ, enough to pay
for the split since s(T)+s(E − T) = 2λ. Continue until every bit is
constant in every child. Unpaired labels can always be finished by
inversion matching within their final problems.

## A price test

Give the supplied ideals arbitrary nonnegative prices. It suffices
to pay the claimed multiple of the total priced slack in one
perfect matching. Scaling and finite minimax then give one law for
all the masks simultaneously.

Split on all masks of initial zero slack first. This creates no
pairs and increases no slack by (1). Zero-price masks can be ignored.
Normalise the remaining positive prices to sum to one. If none
remain, finish in the live problems. Otherwise the original priced
slack B₀ is at least one by integrality. Use the fixed quantities

    D(x,y) = total price of masks separating x,y,
    c(x) = total price of masks containing x.

Write S for current total priced slack. At any permanent split,

    S_new ≤ S + Σ_pairs [c(loss) − c(gain)].                   (2)

The pair cost we must pay is D, which can be far larger than the
absolute difference in c. We use c only to control the drift in (2).

### One stage

Start with diameter at most 2t within each problem. Suppose a list
of ideals of total current slack at most J S/t can separate every
remaining pair of distance above t. We will choose the list after
the following preliminary refinement, so we require this property
for any live state.

First split c into bins of width w = t/(2HJ) using a common shifted
grid. Each threshold is an ideal. Each split only decreases S, and
cannot increase the slack of any other threshold, by nesting and
(1). Averaged over the shift, the sum of the threshold slacks before
splitting is at most S/w. Indeed for each of the two answers the
integrated rank deficit over superlevel sets equals its c-score gap
to a maximum basis by greedy. This gap is at most the sum of the
priced mask deficits. Choose a shift with at most S/w pairs.

Now apply the whole-list split. It uses at most J S/t more pairs,
leaving diameter at most t. The increase in S is at most w per
pair in this second step by (2). Thus if S ≤ 2B₀ at entry,

    next slack ≤ S + B₀/H,
    cost ≤ 2t (S/w + J S/t) ≤ (8H+4) J B₀.

Use t = 2^(−j) for j = 1 through H. The initial diameter is at most
one. The drift bound maintains S ≤ 2B₀ throughout. The final
diameter is at most 1/d, so finishing costs at most one. The total
cost is O(J H² B₀).

### How to get the lists

For arbitrary ideals take ⌈8H/t⌉ draws independently from the original
price distribution. The probability of missing a given pair at
distance above t is at most exp(−8H). There are fewer than 4d² pairs.
The expected sum of current slacks is at most 9H S/t. A union bound
and Markov give a good list with J = 18H, proving the cubic logarithm.
If S = 0 every positive-price mask has zero slack. These samples are
only an existence proof and can be replaced by exhaustive search.

For k laminar families put each price along its root path and select
masks hit by a shifted grid of spacing t/(2k), as in
[partial pairing](PARTIAL_FOREST.md). Each pair's separating nodes
form at most 2k path segments. Missing every segment implies distance
at most t. The expected sum of selected slacks is at most 2k S/t.
Take J = 2k. Repeated masks can be assigned to just one family.

### A finite list of m masks

Instead use at most m stages. At each stage let T be the remaining
total price, an upper bound on diameter. Take remaining masks in
decreasing price until their total reaches at least T/2. Let a be
the last price taken. Use c bins of width a/(2m), then split on this
list for at most S/a pairs. Remove these masks from consideration.
As before S increases by at most B₀/m per stage. Cost is at most
2B₀(2m+1)T/a.

The sum of T/a over the stages is at most 4m. Lay the positive prices
in increasing order along [0,1], and let p(x) denote the price of
the piece at x. The remaining prices occupy [0,T]. On [T/4,T/2]
we have p(x) ≤ a almost everywhere. The intervals [T/4,T/2]
are disjoint up to endpoints since T at least halves. Integrate
1/p(x), whose whole integral is at most m. This gives the quadratic
bound. After the last stage all remaining pairs have price zero.

## Verification

[IdealSplit.lean](../../LinearMatroid/IdealSplit.lean) checks the
promotion matching and its endpoints using the earlier inversion
theorem, a rank inequality for the two fixed children, slack and
complement arithmetic and accumulation of the stage estimates.
The multiset construction, averaging, minimax and overall assembly
are written proofs.
