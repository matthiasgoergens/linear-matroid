# Switching to the complementary pool

[Fractional pools](FRACTIONAL_POOLS.md) allow overlapping groups with a slightly tighter rank budget.

The [70.1% reduction](UNION_RATES.md) can use a certificate in
**either direction, chosen after the comparisons**. It can even
use different pool sizes at three different prices. This matters
because a low-rank contraction gives us the complementary pool for
free. Insisting on the original pool can fail even on eight labels.

## One sufficient condition using only ranks and comparisons

Minimise in a strict order with free unweighted computation. Given
two disjoint bases of size r, make expected O(r) comparisons. Choose
either the given matroid or its dual in reversed order, and work
in that orientation. Write D(x) for known cheaper predecessors.
Choose any seed set Z and any r targets X such that

    x ∈ cl(Z ∪ D(x)) for each x in X,       E rank(Z) ≤ .299 r.

The expectation is required on every order. Z can overlap X.
**This suffices for exact Las Vegas optimisation in expected linear
comparisons on arbitrary matroids.** The construction of such a
preparation remains open. For a fixed transcript and orientation
one can maximise coverage over all seeds at any rank for free.

Indeed let k=rank(Z) and Y=E−X. Contract Z, leaving its labels as
loops. No target wins in this scan, since all its prerequisites
have arrived. Deleting X changes no other decisions. Write N for
this restriction to Y. It has rank r−k and every winner in N
wins globally, by dropping the extra contractions in the greedy
test. This is the [majority construction](../certificates/MAJORITY_CORE.md).

Take Q=N* on Y and **reverse direction**. Its rank is k. Its
losers lose globally in this new orientation. In other words it
is a safe pool, where safety means that all global winners among
the pool labels also win in Q. For general |X|=x the same argument
gives size 2r−x and rank r+k−x. The construction also works with
an extension by seed elements of rank k, provided they lie in the
span of E. Rank and closure then refer to the extension.

## Three prices, with the choice of direction left open

Let d=.299 and b=1.8543993. For a safe pool of size x and rank k
write its score at price a as ax−k. Use the two values of

    u = (e+(c−e)d)/(c+e)

from the two rows of [union rates](UNION_RATES.md#how-to-spend-the-charge).
They lie strictly between d and .42. It suffices to obtain the
following expected scores on each two-base input, using expected
linear comparisons. A different routine may serve each line or row.

* At price .29904 obtain at least δr for some absolute δ>0.
* At each price u obtain at least (u−d)r.

Each run must be safe. The size, rank and direction may all
depend on comparisons and coins. In particular a half-size pool
of expected rank at most dr in either direction meets all tests,
with δ=.00004. We only need the tests on the paired instances of
[shared padding](../structure/SHARED_PADDING.md#the-construction),
for all sufficiently large fixed repetition counts, with a common
δ. The comparison constants can depend on the chosen count.

### The inner experiment

Follow [pool feedback](POOL_FEEDBACK.md#2-getting-the-pool-and-pricing-the-saving)
on a sample of m labels. Pad T pairs of the sample restriction
and its reversed dual in separate consecutive price intervals.
The supplied bases have size (T+4)m and there are 8m padding labels.
On either orientation of the whole padded problem, precisely T
real intervals represent the sample and T represent its reversed
dual. Split Q by its own interval order, contracting earlier pool
intervals before restriction. The local answers concatenate and
ranks add, so each piece is safe in its respective orientation.
Classify the copies **after** the global choice of direction.

Write x,y for the total sizes of the primal and dual pieces divided
by T, and U,V for their ranks on that scale. Cap by Markov as
before, with overflow probability at most ε=10⁻⁹ and empty output.
At the appropriate price u we have

    E[U+V] ≤ dm + u E[x+y−m] + 10εm.

Indeed the required score before dividing by T is (u−d)(T+4)m.
Capping loses at most 2uε(T+4)m and discarded padding contributes
at most 8um. Take T≥4/ε. These expectations hold conditional on
each sample and order.

Recall the overlap calculation. Let Aᵢ,Bᵢ be fractions of the
respective T copies including label i, Yᵢ' its updated posterior
probability of winning the sample, and h=(c−e)d. Safety implies

    E[cU+eV+hy] ≥ E Σ [Aᵢ cYᵢ' + Bᵢ (e(1−Yᵢ')+h)].

This uses only the observed choice of direction. Each fraction
is at most one. The summand dominates

    min(cYᵢ', e(1−Yᵢ')+h) + cu(Aᵢ+Bᵢ−1).

Subtract c E[U+V]. The term cu E[x+y−m] cancels **exactly**.
Thus (c−e) E[dy−V] has the same lower bound as before up to
30εm. All remaining steps use just a uniform dual copy, of
size at most m, and the replay estimate on sample bits. In
particular no lower bound on x+y is needed. In the finite minimax
score one still uses just (c−e)(dy−V), which does not involve the
prior or the union charge.

The [continuous margin](UNION_RATES.md#verifying-the-continuum-inequality)
exceeds .00012. Even charging an extra 30ε per label leaves room
for the same .00010 after rounding and .00009 after 70 levels.
Consequently the certificate routine on any s labels of rank j
has expected gain, counting verified losers minus exact request
volume, of at least

    b(ds−j)+.00009s ≥ b(.29904s−j).

### The outer call

A one-sided projection may lift only one direction. Instead use
shared padding again, now with T pairs of the **whole** n-label
input and its reversed dual. Ask for price .29904. On discarding
the padding we have expected total real score at least

    δ(T+4)n − .29904 · 8n ≥ δTn/2

for T sufficiently large. Choose a real interval of maximum score
among the 2T, or abstain if all scores are negative. Its expected
score is at least δn/4. Apply the certificate routine to that
piece. Its losers give actual decisions on the original problem,
possibly wins. Buy its exact requests recursively and finish on
the residual. Expected child volume is at most (1−bδ/4)n.
Geometric summation proves the theorem. All real pieces are at
most n labels. Padding costs a constant factor in local comparisons
and is never itself a recursive request.

## Can we keep the original targets instead?

**Yes for a represented seed.** Write the vector of each x in X
as pₓ plus a combination of its known earlier labels, with pₓ
in the span of Z. The pₓ give a safe matroid on X of rank at most
k. Indeed an earlier proxy lies in the span of earlier labels.
A dependence of pₓ on earlier proxies therefore proves a global
loss for x. No relative order of the targets has to be learned.

More generally one simultaneous extension suffices in which each
x and its proxy span each other modulo D(x), with all proxies
together of rank at most k. This argument also explains how to
recover certified decisions from a known deletion. In the primal
suppose a set W wins on deleting Z, on every compatible order.
In the reversed dual, each x in W loses after contracting Z.
Putting its known predecessors first and then x gives exactly the
seed test. With a representation we can certify all but at most k
members of W as primal winners by solving the proxy matroid.
Alternatively a rate-p [filter](SAMPLE_CUT.md) costs p|W| expected
exact request volume and leaves at most k/p members unconfirmed in
expectation, with expected linear overhead for fixed p. This applies
to outside-Z winners in [one-sided marking](../lower-bounds/MARK_LEVELS.md)
once the common deletion and passing gates are recorded.

### A four-target obstruction

Take the rank-four Vámos matroid with four pairs A,B,C,D. Denote
one label in each pair by a,b,c,d and its mate by a prime. All
four-sets are bases except AB, AC, AD, BC, BD, where juxtaposition
means union. These exceptions intersect pairwise in at most two
labels, so among possible single exchanges into a fixed three-set
at most one completion fails. This gives basis exchange, and all
triples are independent. Both transversals are bases.

Take X={a,b,c,d}, Z=A, and learn only b′<b, c′<c, d′<d.
Each target lies in the span of the rank-two seed and its
prerequisites, by the three exceptions involving A. At most two
targets can win together, and c then d can both win by starting
with c′,c,d′,d. But every safe matroid Q on X has rank at least
**three**. Write q for its rank function.

* Starting with b′,b forces q(b)=1.
* Starting with c′,c,d′,d forces q(cd)=2.
* Starting with b′,b,c′,c,a forces q(abc)=q(bc)+1. BC has
  rank three and adding a raises it. Similarly q(abd)=q(bd)+1.

Consequently 2q(X) ≥ q(bc)+q(bd)+2 ≥ q(b)+q(bcd)+2 ≥ 5.
The uniform rank-three matroid works. In fact the exact possible
sets of earlier targets when each target wins are

| Winner | Earlier target sets |
| --- | --- |
| a | ∅, b, c, d, bc, bd |
| b | ∅, a |
| c | ∅, a, d |
| d | ∅, a, c |

To check a cell, insert exactly the proposed earlier targets
and all required mates including the winner's own prerequisite,
then test its rank increment. All other predecessors can only hurt.

Even a monotone submodular function with fractional increments in
[0,1], required to gain one on every listed test, costs at least
5/2 by the same argument. Equality holds. Give a one private unit.
Give c and d disjoint units split into halves, and b one half from
each. Count the union covered and truncate at 5/2. This coverage
function is submodular, as is its truncation, and the table verifies
each required increment.

**One comparison removes the obstruction.** If c is cheaper than d,
put b and c in parallel and truncate the resulting three classes to
rank two. In the table the test for a after bd is now impossible,
and all remaining legal tests pass. Exchange c,d for the other
outcome. This agrees with the [two-endpoint algorithm](../graphic/PREDECESSOR_FOREST.md),
which also permits further comparisons. With disjoint copies the
original rank gap adds, since one can put all earlier copies first
and contract their targets in Q before applying the tests.

### Checks

[Lean](../../LinearMatroid/SeedPool.lean) checks the proxy transfer
from simultaneous span witnesses, removal of the suspended labels,
complementary rank arithmetic, cancellation at the two prices and
the rank obstruction from the four tests. The reduction and the
construction of the witnesses are written proofs.
[Exhaustive checks](../../scripts/check_seed_pool.py) verify the
rank axioms and the stated upper bounds on all 5,040 compatible orders.
