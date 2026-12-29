# Sample the middles and reserve both endpoint assignments

[Sampling endpoints](TRIPLE_SAMPLE.md) charges a growing factor on
every exceptional middle. Here we can pay a constant per exceptional
middle. The growing factor moves to a **packing involving marked
labels on both shores**. In particular large complete rectangles and
repeated extreme labels can coexist without either paying per incidence.

Use public lists Xᵧ,Zᵧ on n weight labels, at most n middles, and
active triples x,y,z when x ∈ Xᵧ, z ∈ Zᵧ and w(x) ≥ w(z). Keep roles
separate throughout. Let A,B,K be any cover with h = |A|+|B|+|K|.

For y outside B, allow a marked pair i ∈ Xᵧ ∩ A, j ∈ Zᵧ ∩ K
only if there exist x ∈ Xᵧ − A and z ∈ Zᵧ − K with

    w(j) ≤ w(x) < w(z) ≤ w(i).                               (1)

Let κ(S) be the maximum number of triples i,y,j using y ∈ S with
these properties, disjoint in each of the three roles i,y,j.
The auxiliary x,z need not be disjoint. Write κ for the unrestricted
maximum. In particular κ ≤ min(|A|,|K|). The gap in (1) matters.
A complete active product at y never contributes.

## Guarantee

Put H = 1 + log* (2n), L = ⌈H log₂(2H)⌉ and choose an integer
d ≥ L ⌈log₂(2L)⌉. Include each middle in S independently at rate
1/d. For any fixed ε > 0, expected O_ε(n) comparisons on every input
give a valid cover with expected cost at most

    3h + (d−1) E κ(S) + εn.                                 (2)

One may replace E κ(S) by κ or by the expected number of sampled
middles admitting (1). Thus the surcharge can be bounded by the
smaller of (d−1)κ and the number of middles admitting (1).
The algorithm needs none of the benchmark information. As usual
the additive accuracy is fixed before running it.

## Reserve the extremes

On the **same** sample S solve two transversal matroids. Let F(S)
be the greedy set of predecessors matchable into S, scanning dearest
first. Let G(S) be the greedy set of outsiders matchable into S,
cheapest first. Use the respective lists as eligibility. Fix a
canonical matching of each result for every possible S.

Here is the [one extra row](../certificates/TRANSVERSAL_NOMINATION.md)
observation in the form we need. If y is absent and u ∈ Xᵧ − F(S),
the matching for F(S+y) must assign y some i with w(i) ≥ w(u).
Indeed the maximum matching size through u in the old scan equals
the size strictly before u, since u was skipped. Adding y increases
the former size by at least one by assigning u to y. Restricting
the new greedy matching to the prefix through u attains that
maximum. It must use y, or the old size already sufficed.
Symmetrically v ∈ Zᵧ − G(S) forces an assignment j with w(j) ≤ w(v).
We never compute the assignments with individual rows added.

## Handle the reserved labels cheaply

Find disjoint active triples greedily in three batches. In each
batch take a maximal family of disjoint active paths with the
indicated restriction, remove all their vertices in their respective
roles, then go to the next batch.

1. The middle belongs to S.
2. The predecessor belongs to F(S).
3. The outsider belongs to G(S).

Use the [private-source linkage model](TRIPLE_SAMPLE.md#a-small-linkage-matroid)
on the remaining lists with just the indicated role restricted.
No other restriction is carried into the next batch. A triple
touching a reserved role cannot survive its batch by maximality.
Put every used vertex into the answer. For t paths this costs 3t.
They are jointly disjoint, so they also remove at least t distinct
benchmark marks. We pay only for used vertices, even when many
reserved labels occur in no active triple.

The two transversal ranks are at most |S|. In each linkage problem
the private basis differs from the optimum by at most |S| real
paths, since each path consumes one member of the restricted role.
Use [rank and prediction repair](../repair/ROOT_REPAIR.md), equation
(2), with a zero prediction for the two transversal bases and the
private prediction for each linkage. Each call costs expected

    O(n + L |S| log₂(2L))

comparisons, including when its lists depend on earlier answers.
There are five calls and E|S| ≤ n/d. This is where the lower bound
on d enters. Unweighted flow and matching computations are free.

## A single rectangle per remaining middle

Keep all surviving nonreserved roles. At each remaining y replace
the active pairs by the product of their two projections. This is
the [last rectangle](TRIPLE_TRIM.md#exact-stars-and-one-extra-rectangle)
with no trimming, using the remaining lists. It needs one minimum
and maximum per middle and two threshold tests per proposed pair
of endpoint and middle roles. The tests are specified implicitly.
The [two-list cut](../certificates/WITNESS_CUT.md) with public bridges
as in [trimming](TRIPLE_TRIM.md#optimise-the-products-together)
covers all these products within expected additive εn of optimum.

Let bad(S) count the surviving middles whose product contains a
pair x,z avoiding the original marks at all three roles. Paying
for those middles and all remaining marks suffices. This brings
the expected total to at most 3h + E bad(S) + εn, since
3t + (h−t) ≤ 3h.

## Why a false pair charges two distinct assignments

At such a y we have w(x) < w(z) by benchmark coverage. The two
projections provide surviving u,v with w(u) ≥ w(z) and w(v) ≤ w(x).
These labels are outside F(S),G(S) respectively. Insert y in the
sample. The two assignment inequalities give i,j satisfying (1).
The original triples i,y,z and x,y,j force i ∈ A and j ∈ K.
Thus y qualifies under the two canonical assignments at S+y.

On a fixed sample T, the qualifying sampled middles form a packing
of size at most κ(T), since both assignments are injective. For
each y the probability of a sample omitting y is d−1 times that
of the same sample with y included. Sum the implication above over
all missing coins, then all y. This gives

    E bad(S) ≤ (d−1) E κ(S).

Using independent samples for the two assignments would invalidate
this particular single-coin argument. The claim also holds if
later choices are random, since the implication holds for every
outcome of those choices.

## Comparison with the two previous methods

Take an integer m tending to infinity and let ℓ = ⌈1+log* m⌉.
Use two disjoint systems.

* Give m middles private xᵢ,zᵢ and the same ℓ exceptional predecessors
  and ℓ exceptional outsiders. The order is exceptional outsiders,
  all xᵢ, all zᵢ, exceptional predecessors. Buy the exceptions.
* Give ⌈m/ℓ⌉ more middles private complete active products of size
  ℓ by ℓ each. Buy those middles.

Here n = Θ(m), h = o(n) and κ ≤ ℓ. At the smallest permitted d,
(2) gives arbitrarily small fixed output density for sufficiently
large inputs. For any fixed trimming depth the first system leaves
m disjoint artificial triples in the tail products. For the endpoint
sampling rule the second system costs Ω(m) in expectation, since
a constant fraction of its middles get no sampled left endpoint
and are projected in full. This compares those specific algorithms.
An algorithm splitting the publicly disjoint systems could also
handle this example. The bound (2) does not require such a split.

The remaining obstacle is a large packing in (1). This is a
conditional certificate method for the [batch problem](BATCH_COVER.md),
not a construction of good proposed bases on arbitrary matroids.

[Lean](../../LinearMatroid/MiddlePilot.lean) checks the prefix rank
implication, the two forced marks and the shared-sample mass bound
given the assignment and packing hypotheses. The reductions and
comparison costs are written arguments. [Checks](../../scripts/check_middle_pilot.py)
enumerate all samples and covers on small random list systems.
