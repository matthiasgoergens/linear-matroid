# Choosing even one listed reference and split can require sorting cost

[Forecast deadlines](FORECAST_DEADLINES.md) impose timely certificates for
every correct plan. What if we only have to choose **one** good plan?
Even without deadlines, adaptive forecasts or any requirement to
certify the output, the extra logarithm can be necessary.

Here is the precise limitation. A menu entry gives an ordered
partition and a reference basis saturating its block prefixes. Score
it by the minimum vertex cover size of the **improving crossing
exchanges at that reference**. This score bounds the error from
solving the slices by [improving cuts](../exchanges/IMPROVING_CUTS.md).
Suppose some entry scores zero.

**Theorem.** For sufficiently large integers H and g ≥ H there are
simple 3-vertex-connected graphs on N = 12gH edges with a public menu
of description cost O(g log H) bits per entry. On a distribution of
strict edge orders satisfying the promise, choosing any listed entry
of score at most g/4 with probability at least 2/3 costs

    Ω(gH log H) = Ω(N log H)

expected comparisons. Unweighted computation is free. Even the
sorted order of all anchors in the construction is supplied. There
are only H different partitions. Every improving crossing graph is
a matching. In particular H = g gives Ω(N log N) with only
O(√N log N) bits per entry. We can also take H of order log* N.

**The optimum itself is fixed.** Every listed partition works
perfectly if we are free to change its reference. The lower bound
is on selecting a listed *pair*. It does not apply to the search
over all compatible bases in [future trees](../general/FUTURE_TREES.md).
This is a reason to keep that freedom even when a short joint menu
is available. Nor does the bound say we pay this cost on every
level of a recursive algorithm.

## Hide one word among H columns

There are g rows and H columns. Entries are digits 0 through H−1.
A plan names a column and a word of g digits in a public list C.
Its score will be the Hamming distance from that column to the word.

Under the null law all digits are independent uniform. Under the
planted law pick a uniform column J and replace it by a uniform
entry of C. The other columns remain independent uniform. Take

    M = ⌊H^(g/4)⌋,     t = ⌊(g/8) log₂ H⌋.

C has M entries, with repeats allowed. For any fixed C, except
with probability at most

    (H−1) M 2^g H^(−3g/4) = o(1),

all plans scoring at most g/4 name J. Indeed a specified word needs
agreement in at least 3g/4 coordinates of an unplanted column.
Choose those coordinates and take a union bound. No separation
between words on the planted column is needed.

## A list that passes every short comparison test

All weights below are public functions of at most one digit apiece.
For a fixed column, once the others are fixed, each comparison is
a Boolean function of at most two of its g digits. There are only
polynomially many *relevant* such functions. Compare any two edge
IDs and substitute, for any outside digits they use, any of H
possible values. There are at most N²H² choices, plus constants.
Include all choices of designated column, multiplying by at most H.

Choose C so that every depth-at-most-t binary test tree over these
functions has acceptance probability within 1/64 of its uniform
probability when run on a random entry of C. Such a list exists.
Draw M uniform words independently. For any fixed test, the empirical
mean of its acceptance bit deviates by more than 1/64 with probability
at most 2 exp(−2M/64²) by Hoeffding's inequality. Padding out the
trees gives log test count O(2^t log(NH)) = o(M). Take a union bound.
The guarantee includes trees designed after C is published.

## Why arbitrary comparisons and adaptive stopping don't help

Cap an algorithm at D = ⌊Ht/16⌋ comparisons, including on null inputs.
An algorithm defined only on the promise can be extended arbitrarily
off it at this depth. Fix its coins. For each column j consider the
event

* either at least t comparisons touched j,
* or the algorithm output column j.

A comparison touches a column if either edge depends on it. Fix all
columns except j. Simulate the algorithm, skipping tests whose answers
are now fixed by the outside, and accepting immediately upon the t-th
touch. This event uses a depth-at-most-t test on column j. Thus its
probability when j is planted exceeds its null probability by at most
1/64. The outside has the same law in the two experiments.

On one null run at most 2D/t columns reach t touches. At most one
other column is output. Average over j, the outside and the coins.
The probability of naming J on the planted law is at most

    2D/(Ht) + 1/H + 1/64.

This plus o(1) bounds the probability of a good plan. Removing the
cap can add at most the probability of exceeding it on the planted
law. Thus success probability 2/3 requires expected cost Ω(Ht).
This argument also allows comparisons between different columns.

## A graphic realisation with one crossing per wrong digit

For each row i make two groups, positive and reflected. Each group
has a hub and 2H arms, one anchor per digit and one target per
column. An arm is a two-edge path from a common root through a
private vertex to the group's hub. Call its first edge a connector
and its second a price. Finally put one cycle through **all** private
vertices. There are 4gH arms and 12gH edges. The graph is simple.
After deleting any two vertices, if the root survives it joins all
remaining private vertices. Otherwise the cycle has lost at most
one vertex and still connects them. Each surviving hub retains a
neighbour. This proves 3-connectivity.

All connectors come first, then prices, then cycle edges. Within
prices give anchor a key 2a. Give the target of column j in row i
key 2x+1 in the positive group and 2(H−1−x)+1 in the reflected
group, where x is the digit at (i,j). Break ties by public ID.
These numbers specify inputs only. The algorithm sees comparisons.

For plan (j,w), use all connectors and one anchor price per group
as a spanning tree. Select anchor wᵢ in the positive group and
H−1−wᵢ in the reflected group. Use one block per group containing
its arms except for the **price** of target j. Put these group
blocks first in any fixed order, followed by all remaining edges
as singletons. The tree spans each prefix within that prefix.
Indeed each group block contains its entire local tree, and all
subsequent singleton edges are spanned.

A nontree price has a fundamental path consisting of its connector,
the selected anchor's connector and the selected anchor price.
Only the last can be an improving exchange. Only target j can make
such an exchange across blocks. Cycle edges are too expensive to
improve. Thus the two groups contribute exactly

    [x < wᵢ] + [H−1−x < H−1−wᵢ] = [x ≠ wᵢ].

Different improving edges have distinct endpoints. Their count is
the cover number, as claimed. The reduction also works for a menu
of signed disjoint comparisons by keeping only those target versus
anchor tests.

Reading all digits by binary search against the anchors matches
the lower bound. Yet choosing anchor zero in every group gives the
true optimum on every input and respects **all** the partitions.
In fact for any one of these partitions we may minimise the score
over its Cartesian product of per-group anchor choices independently.
The code constraint on the reference choices is what made the
listed search hard.

## Checks

[Lean](../../LinearMatroid/PlantedSplit.lean) proves the reflected
digit identity, the depth and acceptance of the stopped simulation,
the conditional transfer given the short-test guarantee, and the
null count with up to two columns touched per comparison. The
probabilistic construction, averaging and graphic realisation are
written proofs.

[Small graph check](../../scripts/check_planted_split.py) enumerates
all 128 input/word/column triples for g = H = 2. It tests connectivity
after every pair of vertex deletions, computes exchanges by direct
tree replacement, checks the matching and score and independently
runs Kruskal. The test concerns the graph identities only.

[Face components](../exchanges/FACE_COMPONENTS.md) give a positive
replacement using any compatible reference, with a linear separation
from even the best single-reference certificate on a fixed transcript.
