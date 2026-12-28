# A random order can hide the whole optimisation problem

The [rare pair example](LEAKAGE_RATE.md) hides one exchange.
Here an arbitrary matroid optimisation problem survives inside a
matroid whose random prefixes look like those of a uniform matroid.
Even matching the **actual** winner marginals to the synthetic ones
does not rule this out.

**Reduction.** Universal Las Vegas linear expected comparisons are
equivalent to the following distributional task. For every matroid
and known prior with the properties below, give a comparison tree
correct on all orders with prior-mean cost O(N), uniformly over
the class. Randomised trees are allowed.

* The N labels form two bases, with rank R = N/2. Every set of
  size at most 0.4N is independent and every set of size at least
  0.6N spans. Every cut has connectivity at least the smaller of
  0.4N and its smaller side size.
* With probability at least 1−δ over a **uniform random permutation**,
  every prefix P and every set X with |P △ X| ≤ N/20 satisfy
  r(X) = min(R, |X|), simultaneously. Here δ = (9/10)^(N/10).
* For every label, its probability of winning under the **real prior**
  is exactly its probability of winning under the uniform permutation.

In particular [calibration](CALIBRATED.md) can take every offset to
be zero. For large N the entire vector of synthetic threshold
partners has total variation distance at most δ from its analogue
for ordinary selection. Each winner probability is within δ of
1/2 and each off-diagonal partner probability is within δ of
1/(N−1). This is a statement about initial statistics. The
unweighted matroid is known, and a solver can exploit its structure
or recalibrate after comparisons.

## Padding and the rank window

By [the two-basis reduction](../projections/PARTIAL_STEP.md) start with an arbitrary
matroid M on 2r labels E supplied as two bases. Use [free padding](../lower-bounds/SHUFFLE_BARRIER.md#hiding-the-direct-sum-in-a-highly-connected-matroid)
with k = 4r coextensions C followed by 4r extensions D. Now N = 10r,
R = 5r, and the new rank on X, writing a = r_M(X ∩ E), d = |X ∩ D|,
is

    min(5r, |X|, a + 4r + d).

The two-basis and connectivity assertions follow from the padding
formula. For the large-set assertion use |X| ≤ 4r + 2a + d since
E splits into two independent sets. For the small-set assertion use
the third term directly. Place C first, the unknown order on E next
and D last. Greedy then takes C and exactly the old optimum, since
contracting C recovers M on E. Every comparison involving padding
is free to simulate.

Let H be the first 5r labels of a uniform random permutation. Except
with probability at most δ it contains at least 3r/2 labels of D.
Indeed for Z = |D−H|, expand 2^Z as a count of subsets of D−H.
Any fixed j-subset is missed with probability at most 2^(−j) by
sampling without replacement. Thus E 2^Z ≤ (3/2)^(4r) and

    Pr[Z > 5r/2] ≤ ((3/2)^4 / 2^(5/2))^r ≤ (9/10)^r.

On the good event take any prefix P and any allowed X. If P ⊆ H
then |H−X| = 5r−|X|+|X−H| ≤ 5r−|X|+r/2. If H ⊆ P then
|H−X| ≤ r/2. Hence

    d ≥ 3r/2 − r/2 − max(0,5r−|X|).

The third rank term cannot reduce the uniform rank. In particular
for r ≥ 2 we may omit each label i from the permutation and test
when the resulting prefix spans i. The prefix ranks with and
without i are all uniform, so the partner is precisely the R-th
other label. Coupling by the same permutation gives the joint
total variation assertion. This comparison even allows arbitrary
rank queries in the stated neighbourhood of every prefix, with
no union bound over the queries.

## All shallow minors at once

There is a stronger consequence for algorithms that recompute the
unshifted partner probabilities on smaller instances. On the same
good permutation, choose any disjoint sets U,V totalling at most
N/20−1 labels. Contract U, delete V and use the induced permutation.
Each prefix on the remaining labels is the restriction of an old
prefix. Adjoining U changes the old prefix by at most |U|+|V|,
leaving one more edit to test the threshold for any remaining i.
As U is independent, subtracting its rank gives exactly uniform
prefix ranks of rank R−|U|, including the tests omitting i.

This holds simultaneously for **all** these minors. For each fixed
minor, its induced permutation is uniform, so its entire partner
law is again within δ of that for selection at its own rank and
size. Even the joint laws over all minors coupled through one
permutation are within δ. This does not assert uniformity conditional
on choosing a particular minor by observing that permutation.

## Match the marginals exactly

Fix **any** prior on the core order and use the padded order above
on the hard branch. Let h be the resulting vector of membership
probabilities and p the membership probabilities on a uniform
permutation of the padded matroid. By the coupling, |pᵢ−1/2| ≤ δ.
Take r large enough that δ ≤ 1/16. Smaller cores can be sorted.
Set

    x = (4p−h)/3.

Every coordinate lies in [1/4,3/4], the total is 5r and the total
on D is at least r. This is a mixture of indicators of 5r-sets
containing at least r labels of D. To see it, round two fractional
coordinates within one side of D versus its complement by moving
mass between them to either endpoint, choosing probabilities to
preserve their means. At most one fractional coordinate remains on
each side. If two remain, their sum is one. Round that pair in the
same way. The total on D rounds to its floor or ceiling, both at
least r. Every resulting set is a basis by the rank formula.

With probability 1/4 run the hard branch. Otherwise put such a
rounded basis first, with arbitrary fixed internal orders. The real
answer has marginals h/4 + 3x/4 = p exactly. No order-dependent
work is needed to choose this prior given the original law.

## Why this gives the worst-input reduction

A solver of mean cost cN for the mixed prior costs at most 4cN
on average under the original prior by conditioning on the hard
branch. Simulate it on the core as above. Correctness holds even
off support. This works for every prior on the core separately.
Prune repeated comparisons, then apply finite minimax on orders
and deterministic correct trees to obtain one randomised solver
with that bound on every core order. The two-basis reduction carries
this to arbitrary matroids, using fresh randomness at each step.
The reverse direction follows by averaging.

The correction branch is cheap, and the hard branch can be exposed
by comparing the padding. Thus this construction says nothing
against [hard-sequence arguments](HARD_SPLITS.md) that require
stability under cheap observations. In fact the split after the
first 4r labels can expose a linear rank surplus. A useful next
target is a statistic that becomes informative **after** exploiting
the real prefix ranks.

[UniformWindow.lean](../../LinearMatroid/UniformWindow.lean) checks the
rank window and tails, recovery, correction bounds and two-coordinate
rounding arithmetic. [ShuffleBarrier.lean](../../LinearMatroid/ShuffleBarrier.lean)
covers the padding inequalities. Concentration, the full rounding
process, the coupling and minimax remain written arguments.
