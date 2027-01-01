# Decode regions by sampling matroid problems

Suppose a partition of the labels into regions is known. In the
true minimum basis G most regions are nearly unanimous. The labels
in one region have **different** weights. How do we find the bits?
Replacing a region by a comparison key can lose almost all the
information, even on a direct sum of uniform matroids.

Here is a sufficient condition using a fractional collection of
local matroid problems. We do not need a prior vote for the regions.
The collection may overlap, and a local problem may use many labels
of the same region. All computation except comparisons is free.

## Fractional rows

Write n for the ground size and k for the total minority count,
summing over regions. Fix the true majority target bit of each region,
breaking ties publicly. A row R is a subset of labels with a specified
matroid on them. Its answer Y_R is the greedy basis on the **original**
weights restricted to the row. Assign nonnegative rational masses
w_R, and choose a parameter a ≥ 1. Require

1. For each label x, the mass of rows containing x is at most 1.
2. For each region U of size d,

       Σ_R w_R min(|R ∩ U|, d/a) ≥ d/2.

Write b = Σ_R w_R |Y_R △ (G ∩ R)| for the actual weighted error.
Neither b nor k needs to be known.

**Theorem.** Seven passes produce a forecast of G with expected
Hamming error at most k + 280(k+b), using at most 14n/a expected
ordinary solver volume and no other weight comparisons. A call of
volume v asks for the greedy basis of an ordinary v-label matroid.

In particular, write H = 1+log* n, L = ⌈H log₂(2H)⌉ and
P = ⌈L(1+log₂ L)⌉. With a ≥ L and k+b = O(n/P) we get exact
optimisation in expected **O(n) comparisons** by the
[general solver](../general/FUTURE_TREES.md) on the calls and
[one repair](../repair/SAMPLE_POTENTIAL.md) on the original instance.
The last repair works from arbitrary masks.

### Finding the rows without weights

For a fully structural test use the restriction of the original
matroid on each allowed R. All original winners there survive, so

    |Y_R △ (G ∩ R)| = r(R) − |G ∩ R| ≤ r(R)+r(E−R)−r(E).

The same upper bound holds for a minor formed by contracting some
outside labels and deleting the rest. Both answers lie between the
greedy sets of the full contraction and the restriction, whose
sizes differ by the displayed connectivity. Thus we can minimise
the sum of weighted connectivities subject to the two conditions
by a finite linear programme. Even the exponential list of all
subsets is permitted. The actual error test may do better, for
example for rows that are cheap prefixes.

For a direct sum one may take the summands with unit masses.
It suffices for each U to retain at least half its size after
capping its contributions to individual summands at d/a. No
common occurrence count is needed. This includes summands whose
own optimisation could be as hard as the general problem.
Conversely every region must have size at least a/2, since
the mass of rows touching it is at most d and the capped sum is
therefore at most d²/a.

## A pass with a common arrival rate

Normalise the masses to probabilities p w_R where p is the
reciprocal of total mass. Ignore empty ground sets. Put x = pa/2,
at most one by condition 2. Draw independent rows with replacement.

For region U and row R put t = |R ∩ U|. Nominate a uniformly
random member of the intersection with probability min(1,at/d),
zero when empty. The overall nomination probability is at least
x. Thin by a fixed region-specific factor so it is exactly x.
All these coins are independent of past draws and comparisons.
In particular, conditional on R each particular label in U has
nomination probability at most a/d. Different regions may arrive
together.

In each drawn row force the already committed regions, contracting
guessed winners and deleting guessed losers. Solve on **all**
remaining row labels. For each fresh region with a nomination
commit its nominated label's returned bit to the entire region.
Finish when all regions have arrived. Rows that cannot change the
state can be skipped by conditioning. The unskipped clock is
convenient for the proof.

Before draw j+1 a region is fresh with probability (1−x)^j.
A label is in the next draw with probability at most p. Summing
the geometric series gives expected volume at most np/x = 2n/a
per pass. Unlike the [earlier five passes](../repair/ROW_VOTE.md),
the volume includes nonvoting labels of every fresh intersection.

## The error charge

Set K = k+b. Before one draw let W be the total size of regions
already committed contrary to their targets. In expectation at
most p(K+W) fresh row answers are wrong relative to target.
Indeed the [spill bound](BATCH_SPILL.md) charges altered fresh
decisions to the discrepancies in forced row positions. Across
fresh and forced labels the original row answers disagree with
the targets in expected at most pK positions by condition 1 and
the definition of b. The previously wrong commitments cost at
most pW more.

A wrong fresh label of a size-d region creates mass d with
conditional probability at most a/d. Row answers are independent
of the nomination coins given the row and past. Thus the expected
new wrong mass is at most 2x(K+W), and at draw j+1 it is at most

    2x K (1+2x)^j

after averaging. One late error might still be expensive.

Take independent passes and use majority. For any four passes
all wrong on the same region, charge the earliest wrong arrival
among them, allowing ties. In a distinguished pass at draw j+1
the other three must still have been waiting before the draw,
independently with combined probability (1−x)^(3j). The expected
charge is at most

    Σ_{j≥0} 2x K [(1+2x)(1−x)³]^j ≤ 2K,

since (1+2x)(1−x)² ≤ 1. There are four distinguished positions
and 35 quartets among seven passes. Thus majority errors against
the targets cost at most 280K. Add k to return to individual bits.

## Hidden regions

Use the graph and hypotheses of [region recovery](CUT_REGIONS.md)
and additionally suppose O(n) active edges cross the winner cut.
Set aside isolated labels with known status by forcing them in
the original matroid. Suppose the hidden partition passes the
structural row test above at a = L with cost O(n/P) in the remaining
minor. Add that test to the search for a partition on the sample.
The true partition qualifies on the good event. The output agrees
with it outside O(n/d) labels, where d now denotes the graph degree
scale. The true partition has O(n/d) minorities by expansion. Copy
its majority bits to the corresponding recovered regions, arbitrarily
on regions with no remaining overlap. This incurs O(n/d) errors,
so actual minority mass in the recovered partition is at most that.
Use the rows found for the **recovered** partition. Testing during
search avoids assuming stability of the row caps under small edits.
The same trial limits and exact repair as in region recovery apply.

## Why even all common order statistics can fail

Here a sweep assigns every group one priority by applying the same
statistic to its sorted vector of prices. Run ordinary greedy with
each group consecutive in priority order and report the resulting
basis, including identities within groups. The group interiors may
be given in sorted order for free. The sweep returns no comparisons
from its implementation. Require that increasing every coordinate
strictly increases the statistic. This includes every order statistic.

Take m positions, each with two groups of size 2h. Use slots
0 through m with h independent lanes each. Each lane has capacity
two at interior slots, one at the ends. At position i = 0,…,m−1,
each group has one label in every lane of slot i and one in every
lane of slot i+1. Choose independently which group is early at
each position. Give the two halves the following base times.

| Group | First half | Second half |
|---|---:|---:|
| Early | 10i | 10i+11 |
| Late | 10i+9 | 10i+12 |

Multiply times by h and add the lane number from 0 to h−1.
Every group has the same internal order in every world.
At the shared slot of i and i+1 the true order in each lane is
early i+1, early i, late i, late i+1. Hence precisely the early
groups win, completely. The late groups constitute another basis.

Every coordinate of the late vector at i precedes the corresponding
coordinate of the early vector at i+1. Thus **every sweep** puts
both groups of i before either group of i+1. In a shared lane both
copies from i win regardless of their order. Only the end slots
reveal a bit. Fix those two bits. Even an adaptive sequence of
these sweeps has identical outputs on 2^(m−2) distinct optima.
Under independent fair interior bits any prediction from these
outputs has expected error at least 2h(m−2).

This separates the oracle from the actual comparison model.
Comparing the two first labels at each position immediately solves
the example. Also, the lane summands pass the fractional test for
a ≤ 2h with b = k = 0. The obstruction does not cover different
statistics for different groups or calls on chosen minors.

[Lean](../../LinearMatroid/RegionVotes.lean) checks the weighted
charge, geometric factor, finite-horizon bound, majority arithmetic
and local chain inequalities. The sampling model and reductions
are written proofs. A [regression](../../scripts/check_region_votes.py)
checks all 256 interior patterns on ten positions at three widths.
The missing step for arbitrary matroids is to produce inexpensive
votes when good row samplers do not follow from connectivity.

[Exchange lifting](REGION_EXCHANGES.md) gives another structural test
and handles dispersed sums even with large connectivity.
