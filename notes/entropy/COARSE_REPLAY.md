# Replay from unordered batches, even with moving errors

[Robust replay](ROBUST_REPLAY.md) allows adversarial erasures and
exponential excess at the scale of the record comparison rate.

The random sample in [blind replay](BLIND_REPLAY.md) can forget a
superlinear number of bits of ordering information. Even a soft heap
with unordered reports gives enough information, at a suitable error
rate. No lifetime limit on the number of corruptions enters the proof.

## Statement

Suppose expected linear comparisons fail for arbitrary matroids.
Use the record rate R, sample size s = ceil(n/√ln R), and per-target
budget b = floor(exp(√ln R/200)) of blind replay. Fix an observation
channel Y before choosing the near-record prior. It draws an independent
uniform s-subset S. It gives S and a proposed permutation of S. Allow
any random proposal which, at every prefix length j, misses at most
e = O(√R) of the first j labels of the true sample order. No identities
of the mistakes are given. The proposal can also depend on the full
order, but the channel uses randomness independent of the experiments.

There are near-record priors with all three conclusions of blind replay
for this Y. In particular, for every preliminary experiment P of expected
cost o(n√R) and every subsequent adaptive chain experiment T making at
most b requests per target,

    H(T | P,Y) = o(n).

Neither experiment sees the channel. One such T has entropy at least
(1−o(1))bn given P. A pair of disjoint uniform samples, with each
proposal drawn from its channel given the order and its own sample,
therefore still share at least (1−o(1))bn bits given P and their
identities. This is a necessary condition on hypothetical hard inputs.

Two examples of Y are useful.

* Report the true sample in successive **unordered buckets** of size
  floor(√R), with a possibly shorter last bucket. Flatten by ID. This
  coarsening merges exp(Θ(n√ln R)) sample permutations per output,
  by multiplying the bucket factorials. This counts possibilities,
  without assuming that they are equally likely under the hard prior.
* Insert S and drain by the [first-report contract](../heaps/DRAIN_GREEDY.md)
  with excess e. Keep only first reports, breaking simultaneous arrivals
  arbitrarily. After j extracts, the true first j are among the first
  j+e reports. At most e are missing from the first j. This includes
  empty reports and repeated names. Here the relative error e/s tends
  to zero. A constant relative error is not covered.

## A code for all cuts of a growing chain

Let the final chain consist of q pivots. We must answer comparisons
against S **as pivots arrive**. The identities of future pivots can
depend on the very answers we are sending.

First send the full ordered binary tree shape of the pivot insertions
in 2q+1 bits by preorder with nulls. A given insertion happens at a
known current gap. Regard that gap as a pending subtree, initially
the whole tree. Its root gives the final inorder index of the new
pivot and its children replace the gap. No interleaving of left and
right insertions needs to be specified. Use a public insertion order
for an initial known chain.

For pivot j in final increasing order, let c_j count sampled labels
at or below it. Send the weakly increasing sequence of c_j in s+q
bits by a merge word, putting the sample copy first at equality.
Use the first c_j proposed labels as the predicted prefix. Relative
to the true prefix there are at most 2e wrong bits in this column.

For each sampled x let g(x) count pivots strictly below x, and
let f(x) be the analogous count obtained by counting the predicted
prefixes **omitting** x. Send the signed corrections g(x)−f(x) in
label order. Counting wrong bits by columns gives

    Σ_x |g(x)−f(x)| ≤ 2eq.

Send a sign and a gamma code for one plus the magnitude. By concavity
the total message costs at most

    3s + 3q + 1 + 2s log₂(1 + 2eq/s) bits.                     (1)

The test that pivot j is strictly cheaper than x is exactly j ≤ g(x),
numbering from one. Equality of IDs is public once the pivot arrives.
The corrections use the final tree but the decoder never needs to
know future IDs. In particular successive substitutions of a different
set of e labels need no separate masks. The same proof works with
the sum of column errors in place of 2eq.

## The proxies need no internal sample order either

Tilt the prior using this Y in place of the full suborder, as in
[blind replay](BLIND_REPLAY.md#tilt-the-prior-on-the-very-same-matroid).
The gap bound n√R and conditional information price are unchanged.
All bracket estimates there depend only on the independent sample
identities and the gap bound. Strengthen the estimate on q by using
parameter ceil(√R) in [chain sandwich](CHAIN_SANDWICH.md). Its
O(n√R) extra comparisons are for the analysis only. The decision
price and O(n/√R) uncertified chain members give E q = O(n/√R).
Thus (1) costs o(n) in expectation by Jensen, since s=o(n) and
e E q = O(n).

Temporarily supply the basis G. The exceptions in blind replay
still cost o(n) bits including their actual replies. For every other
target choose its extremal sampled exchange neighbour just as there.
Although the decoder cannot look up a maximum in the proposed order,
two histograms suffice. Give the number of times each sampled label
is used, separately for maxima and minima. These cost at most
2 log₂ binom(n+s,s) + O(1) = o(n) bits. Given G, S and the exception
mask the eligible sets are known. Any feasible assignment with those
counts has the same sum of true ranks as the extremal assignment,
so agrees at every target. The decoder can enumerate assignments.
Every requested comparison now follows by the gap code or an exception
reply, hence H(T | P,Y,G) = o(n). The tilted price removes G as before.

The high-entropy experiment and the two-sample argument are unchanged.
This does not give an algorithm that observes Y cheaply. It does
identify precisely how the cost of coarsening depends on chain size.

[Lean](../../LinearMatroid/CoarseReplay.lean) proves the correction budget
by double counting and the comparison recovery rule. The adaptive
tree code, entropy estimates and application are written arguments.
