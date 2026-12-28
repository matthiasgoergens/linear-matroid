# Selecting the comparison graph adaptively matters even at entropy cost

The [batch barrier](BATCH_BARRIER.md#even-prediction-needs-adaptive-comparisons)
forces a fixed list of comparisons for prediction to have many edges.
Perhaps we can afford all those directions by [graph entropy](../entropy/STAR_ENTROPY.md),
using arbitrary adaptive comparisons to learn them?

**Theorem.** There is a prior on strict orders of a binary matroid
on n labels, given as two bases, with the following properties.

* Exact optimisation costs O(n) comparisons on average under the
  prior, by an algorithm correct on every order.
* Pick a graph D independently of the actual order, possibly using
  the prior and private coins. Predict a rank-sized set from the
  directions X_D alone, with at most n/96 expected missed winners.
  Even averaged over the prior and coins, **learning those directions**
  requires Ω(n log₂ log₂ n) comparisons. The entropy bound still
  holds conditional on the true optimum G.
* We can couple two orders from the prior with Ω(n) disjoint
  feasible inverted exchanges in expectation. Every fixed graph
  with O(n) conditional entropy catches only O(n/log₂ log₂ n)
  exchanges on average.

Thus the fixed-graph necessary condition at the end of
[exchange packing](../exchanges/EXCHANGE_PACKING.md) can hold on an easy prior.
The adaptive version is important. In the lower bound even comparisons
outside D can be used to learn X_D. Giving their answers to the
predictor as well would change the problem.

## Hide one coordinate

Use n = 2^(d+1) and the binary columns indexed by subsets of [d],

    a_S = e_S,     b_T = ∑_{U ⊆ T} e_U.

Each family is a basis by triangularity. With probability one half
use a uniform random order. With the other half use this cube law.

Choose j uniformly from [d]. For S not containing j, set T = S ∪ {j}.
Visit the blocks (S,T) in increasing binary order of S. Give each
block its own independent fair choice of

    a_T, a_S, b_T, b_S       or       a_T, b_T, a_S, b_S.

Earlier blocks span exactly their coordinate subspace. Modulo it
the four vectors in the first ordering are e_T, e_S, e_T+e_S, e_S.
Thus a_T and the first middle label win. Flipping any one bit
exchanges the middle labels and produces a basis. Put all possible
middle pairs in a bipartite graph K. It has nd/4 edges, maximum
degree at most d, and the endpoints of an edge identify j uniquely.

The adaptive solver compares a_∅ with every a_{i} (singleton index).
Exactly a_{j} precedes a_∅ under the cube law. If there is a unique
such coordinate, read its n/4 middle comparisons and check the
resulting proposed **order** by adjacent comparisons. On success
scan it. Otherwise start [lazy pivots](../pivots/LAZY_PIVOTS.md) from scratch.
Only the uniform branch can reach this fallback. Charge the fallback
even on uniform orders where it is skipped, using fresh coins. This
costs O(n) on average without assuming uniformity conditional on
failure.

## How much entropy a fixed graph must spend

Fix the graph and write m = |D ∩ K|. Conditional on the cube law
and j, all unqueried middle bits remain independent fair coins
even given X_D. Indeed each bit flips only a single adjacent pair.
Each such pair costs one expected bit of symmetric difference
whatever the prediction. There are n/4 − m/d such pairs on average.
Averaging over both branches and dividing by two for missed winners
gives

    E misses ≥ n/16 − m/(4d).

For a random graph take expectations of m. The target n/96 forces
E m ≥ 5nd/24.

Under the uniform law use independent uniform [0,1] keys. Condition
on all b keys. For a given a label with k neighbours in D ∩ K,
its comparisons to them reveal its slot among them. The conditional
slot probabilities are the lengths of the k+1 gaps. Their expected
sum of squares is 2/(k+2), since two fresh uniform keys land in the
same gap precisely when adjacent among k+2 keys. By Jensen twice,
the mean conditional entropy is at least log₂((k+2)/2). Different
a labels give independent slots conditional on all b keys. Sum and
use concavity above the chord from 0 to d to obtain

    H_uniform(X_D) ≥ (m/d) log₂(1+d/2).

Under the mixture, conditioning on the branch and then subtracting
at most n bits for G gives

    H(X_D | G) ≥ (m/(2d)) log₂(1+d/2) − n.                     (1)

For a random D average this inequality over the public graph.
The entropy lower bound for comparison trees proves the claim.

## Explicit coupling

In the uniform branch take identical orders. In the cube branch
use the same j and complement every middle bit. Both marginals
are correct. Pair every disagreement with its block mate. These
are feasible exchanges at both ends, even though the coupled
orders may differ on many blocks. Their expected number is n/8.
The expected number caught by D equals m/(2d), bounded by
(H(X_D | G)+n)/log₂(1+d/2) by (1).

### Independent posterior redraws after actual comparisons

One can even obtain a related coupling of the precise kind in
[adaptive packing](../trees/ADAPTIVE_PACKING.md). A learner identifies
a candidate j as above. Verify the block order by comparing
each block's first label to both middle labels, both to its last
label, and its last label to the first label of the next block.
Leave the middle comparisons unasked. If there was no unique j
or verification failed, solve exactly by lazy pivots. This learner
has O(n) mean cost by the same unconditional charge as before.

Draw two orders independently conditional on this transcript.
On failure they have identical optima. Each success transcript
permits precisely the 2^(n/4) middle-bit strings for its j. Both
prior branches give equal probability to all strings for that j
and equal total success mass across coordinates. Thus conditional
on success, j is uniform and the two strings are independent
fair strings given j. If success probability is p ≥ 1/2, the mean
matching size is pn/8 and D catches pm/(2d) in expectation.
An adaptive tester, in contrast, can recover j on success with
d comparisons and catch the entire matching with n/4 edges.

[The checker](../../scripts/check_cube_entropy.py) enumerates the cube branch
through d = 5 and tests coordinate recovery, the greedy formula,
disjointness of the edge lists and every individual exchange.
The entropy and comparison bounds are written proofs.
