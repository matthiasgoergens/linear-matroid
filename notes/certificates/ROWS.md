# Combining nominations from different bases

In a represented matroid we can drop the common basis in the
[suspended nomination reduction](NOMINATION.md). This gives a new
target for binary matroids. The cost of choosing rows must include any
weight comparisons used in that choice.

**Sufficient condition.** On each input over a given field, choose
O(n) linear functionals on the representing space in expected O(n)
comparisons. For each functional consider the labels on which it is
nonzero. Suppose the union of the cheapest d+1 labels in each such
support (or all if fewer) has expected size at least δn, for constants
d and δ > 0. Either polarity is allowed. Then exact optimisation over
that field takes expected linear comparisons.

Thus we can choose arbitrary cocircuits, mix the fundamental rows of
different bases, or take sums of rows over the field. For binary matrices
the problem is to find a short list of vectors in the row space whose
first few nonzero positions, in the hidden weight order, collectively
cover many columns. Requiring an algorithm for every representation
ensures the hypothesis applies again after projection and duality.

## From coverage to a profitable projection

Start with no labels suspended. In each round nominate the cheapest
unsuspended label in every nonempty remaining support. This uses the
linear expected [set minima bound](../../THEORY.md#verification-and-sampling).
Suspend **all** distinct nominees for the next round. Let H be the
already suspended set, W the current nominees, and h,w their sizes.

After d+1 rounds every label counted in the hypothesis has been
suspended. Indeed, while one remains, its support must spend one of
its cheaper labels in each round that misses it. If z is the maximum
of w−3h over these rounds, the suspended count grows from zero by
the recurrence h' ≤ 4h+z. Thus the union size is at most
z(4^(d+1)−1)/3. In particular the best round has expected score Ω(n).

For that round choose one nominating functional per distinct nominee.
Apply the linear map whose coordinates are these w functionals to all
columns. Its image matroid Q has rank at most w. Each nominee raises
rank over its cheaper unsuspended predecessors, since its own coordinate
is zero on those predecessors and nonzero on the nominee. Hence Q has
rank exactly w and W is the optimum after deleting H. No sorting is
needed to select the map. Every greedy winner in Q is a global winner,
since every linear dependence survives the map.

It follows that the optimum of Q is the optimum of its restriction
to W ∪ H. Use the [dual half-sample](NOMINATION.md#3-pay-only-for-a-half-sample)
on this core. The combined expected recursive size is at most n−z/2.
All children are representable over the same field. The geometric
argument now applies without any additional hypothesis on the row
space of a particular projection.

## Why the projection needs justification for abstract matroids

The natural analogue would seek a rank-w quotient keeping each of
the w chosen hyperplanes nonspanning. Even three hyperplanes with
distinct nominees can prevent this.

Take four disjoint pairs A,B,C,D. On their eight elements take all
four-sets as bases except

    AB, AC, AD, BC, BD,

where juxtaposition means union. This defines the rank-four Vámos
matroid. Indeed the five exceptions intersect pairwise in at most two
labels. Of the replacements for a removed basis member by members of
another basis outside the first, at most one can be exceptional, and
if only one is available it gives the other basis. Each triple extends
to a basis and each exceptional set is a rank-three hyperplane.

Use the three hyperplanes AC, BC, AD, nominating the cheapest element
outside each. Put one element of A first, then one of D, then one of B.
The nominations outside BC, AC, AD respectively are those three labels.

Suppose a rank-three quotient Q kept all three hyperplanes nonspanning.
Write q for its rank function. The deficit r−q is monotone and at most
one. Every union of three pairs spans Q. By submodularity,

    q(A) + 3 ≤ q(AC) + q(AD) ≤ 4,
    q(C) + 3 ≤ q(AC) + q(BC) ≤ 4.

The deficit on A forces q(AB) ≤ 2. Intersecting AB and BC now gives
q(B) ≤ 1. Hence q(BD) ≤ 2 and intersecting BD and AD gives q(D) ≤ 1.
But CD was a basis, so 3 = q(CD) ≤ q(C)+q(D) ≤ 2.

This disproves the simultaneous hyperplane requirement. It leaves
open the possibility of a different lifting method that only needs
to preserve some greedy decisions. [Lean](../../LinearMatroid/Nomination.lean)
checks the rank contradiction given the indicated inequalities.
The representation and coverage argument above is a written proof.

[Noisy partial predictions](NOISY.md) now bypass this obstruction for
the comparison problem. The same coverage hypothesis suffices on
arbitrary matroids, even just on two supplied bases. This uses several
prediction steps before exact repair.
