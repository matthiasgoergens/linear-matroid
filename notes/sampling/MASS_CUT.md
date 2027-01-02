# One local question equivalent to the linear comparison problem

[Half-sampling one group](POOL_CREDIT.md) removes marking in a prescribed direction and permits almost every label to be marked when the direction is flexible.

Minimise in a strict order. Unweighted computation is free. The
following question has a **yes** answer if and only if arbitrary
matroid optimisation admits expected linear comparisons on every
input. Its answer remains open.

Given two supplied disjoint bases partitioning n labels, mark at
least 78% of the labels. Separately mark at least 78% for the
reversed dual. Can we choose either direction and return a nonempty
group X of its marked labels with a safe matroid Q on X of rank at
most .14|X|, using

    E comparisons ≤ C E |X|

for an absolute C on every order? Safety means every global greedy
winner in the chosen direction belonging to X must also win in Q
on every extension of the observed comparisons.

The output can be tiny. There is no need to identify which members
of X lose, and no lower bound on the fraction of marked labels
covered. Both marked sets are arbitrary, and may differ. An additive
constant in the comparison cost is harmless. An additive O(n) per
call would invalidate the argument.

Necessity is immediate. Given the optimum, take all marked primal
losers as loops. There are at least .28n.

## The short proof

Start with everything marked on both sides. After each call unmark
the returned group **only on the side it chose**. Stop when either
side has covered at least .22n. Total returned size is at most 2n.
The conditional expected comparison bound applies on each fixed
order with fresh coins, so the expected cost is at most 2Cn.

On the side that finished, take the direct sum of its disjoint
groups. Safety is preserved and the rank is at most .14 times the
size. This passes every [single-pool test](SEED_POOL.md#three-prices-with-the-choice-of-direction-left-open).
At .29904 the score is at least .22(.29904−.14)n. At either inner
price a<.42,

    .22(a−.14)n ≥ (a−.299)n/2.

This proves sufficiency. More generally for marked fraction f>1/2
and rank fraction p<.29904, it is enough that
(1−f)(a−p) ≥ (a−.299)/2 at the two inner prices with f<1.

## Allowing repeated labels and failed attempts

The next variant allows groups to overlap arbitrarily and pays for
each call according to a numerical violation. Here we use the
[overlapping safe groups](FRACTIONAL_POOLS.md) reduction.

## Force one of two fractional scores

Fix one of the three prices a in that reduction. Its target score B
is .00004r at a=.29154 and (a−.2915)r at the other two prices,
where r=n/2. In each direction maintain a separate set of feasible
mass vectors. Start with

    0 ≤ yᵢ ≤ a,       Σ yᵢ ≥ an−B.

For each returned group in this direction impose also

    y(X) ≤ rank(Q).

If either set is empty, LP duality gives a fractional packing of
the groups already found in that direction with score greater than
B. In detail, the dual minimises Σ(a−yᵢ) under the group inequalities
and yᵢ≤a. To justify the lower bound zero, include every restriction
of each returned group as well, with its actual restricted rank.
These groups are safe. Replacing negative coordinates by zero
preserves feasibility by the inequality on the remaining subset.
All these constraints can be added for free. The packing uses one
common direction, as required.

Otherwise in each direction take the feasible y closest in Euclidean
distance to the vector with all entries a. Mark the coordinates
with yᵢ≥a/2. Indeed the mean of yᵢ/a is at least

    1−B/(an) ≥ .82

since a<.45 at both inner prices. Thus at least .64n coordinates
are marked. For illustration, suppose we have the stronger local
algorithm that accepts marked sets of size at least .64n. Call it
on this pair of sets. Its
answer violates the chosen direction's current point by at least

    y(X)−rank(Q) ≥ (.29154/2−.14)|X| ≥ .005|X|.

The comparison transcript only grows, so all earlier groups stay
safe. A call can ignore earlier comparisons. Its expected cost
bound holds conditionally on the past for each fixed true order
using fresh randomness.

## Pay for every call, including tiny ones

The potential is the sum of the two squared distances. It is at
most 2na². In the changed direction write y' for the new closest
point if the feasible set remains nonempty. Since the segment from
y to y' was previously feasible, the directional derivative gives

    (y−a) · (y'−y) ≥ 0.

Consequently the potential increases by at least the squared
distance between the points, which is at least

    (y(X)−y'(X))² / |X| ≥ .005² |X|.

The final call can cost another n labels. Thus the sum of all
returned sizes is at most (1+2a²/.005²)n on every run, including
any repeated labels. Summing the conditional comparison bounds
proves sufficiency. All closest points here are rational for
rational inputs, by solving on the affine hull of the active face.

## A more flexible equivalent question

We can allow much smaller violations for large groups. At each
price give the algorithm the two current vectors. A safe group in
either orientation earns

    R = max(0, y(X)−rank(Q))² / |X|,

with zero reward for empty output. It suffices that conditionally
on each call, on every true order,

    E[1 + comparisons] ≤ C E R.

Indeed every nonterminal reward is bounded by the potential increase.
The terminal reward is at most na². Truncating after any number of
calls and summing bounds the expected number of calls plus the
comparisons by 3Cna², hence termination almost surely. This version
even allows failed attempts. For example a group of size m with
excess proportional to √m can pay for a constant number of comparisons.

The weighted question can use one universal cap .2915 if desired.
Scale each trial vector down by .2915/a before calling the algorithm.
Require only that both rescaled vectors have mean at least .82
times that cap. A positive violation after scaling remains at least
as large at the original scale. Conversely an exact solution gives
linear reward even under this weaker mean promise, by taking all
primal losers, whose mass is at least (.82−.5)·.2915n.

[Lean](../../LinearMatroid/MassCut.lean) checks the .22 score calculation and the quadratic
progress inequality for lists of rational coordinates, including
the signed bound 2g·gap−g²|X| for every g≥0. Taking g=.005 gives
the marked case and g=gap/|X| gives the positive reward case. The
projection, LP duality and algorithmic reduction are written proofs.
