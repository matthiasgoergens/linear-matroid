# Predict almost the entire basis in one batch

**Update.** [Exact optimisation](../entropy/PRODUCT_EXACT.md) now follows under
the independent reference law by certifying decisions across scales.

A strengthening of [the single-comparison result](PRODUCT_PIVOTS.md).
Take **any** matroid and independent atomless weights with arbitrary
known, possibly different distributions. Use the minimum basis G.

**Theorem.** For each fixed ε > 0 there is a deterministic nonadaptive
list of O_ε(n) comparisons and a decoder returning a basis B with

    E |B △ G| ≤ ε n.

Even an adversary who sees the weights and the algorithm and moves h
labels arbitrarily in the order gives expected error at most

    ε n + O_ε(1) E h

against the **new** optimum. The count h can depend on the draw. We
use the comparison model throughout. Only the offline design of the
list and decoder uses the distributions. There are no comparisons to
external numbers.

The two problems are quite different. In a uniform random order one
can split at a global median and expect many decisions. Here the
weights can be concentrated in tiny disjoint intervals, or a single
label can have substantial mass at many different scales.

## 1. What we'd like to know

Fix 0 < d ≤ 1/8. Partition the line into cells. For each label i call
its cells of probability > d heavy for i. Give each such cell a group
of its own. Combine consecutive remaining cells into light groups of
mass ≤ 2d, closing a group as soon as its mass reaches d or a heavy
cell intervenes. There are at most K = ceil(4/d) groups per label.
Indeed there are at most 1/d heavy cells, at most 1/d full light
groups, and at most one short group per light run.

Imagine knowing just the following data.

* For each i, which of **its own groups** contains its weight.
* Within each cell, the true order of all labels for which it is heavy.

Round every label in a light group down to the left endpoint of its
group. Put ties in ID order, before the real weights in the first
cell. Leave every heavy hit alone. We know the resulting order from
the two pieces of data. Compute its greedy basis.

**Expected Hamming error ≤ 4dn.** Every new winner i would win even
if only i moved. Indeed the other moves could only add predecessors.
Fix the other weights. The first weight T_i spanning i is now fixed.
For a new winner we must have rounded from after T_i to before it.
Only one light group can do this, and it has probability at most 2d
by independence. Loops and coloops cannot change. Sum and double,
since the two answers have equal size. Endpoints have zero probability
under every law. [Lean](../../LinearMatroid/ProductGrid.lean) checks the
one-sided rank implication, uniqueness for separated intervals and
the conversion to Hamming error given equal counts.

If we misclassify b groups, the computed order still agrees with
the ideal rounded order after deleting these b labels. Moving a
single label changes at most two greedy bits. The other labels'
predecessor sets move in one direction, and the rank stays fixed.
Thus misclassification costs at most 2b extra bits. Inconsistent
test answers for one label can be decoded as any one of its groups.

## 2. A grid whose boundaries we can test

Choose L = ceil(1/d), η = d/(2L), and an integer M ≥ 2 specified
below. Sweep the line, closing an elementary interval as soon as
M different distributions each give it mass at least η. Use those
labels as its witnesses. If there is no finite such point, finish
with one last interval. There are at most n/(Mη) completed intervals
by total mass. Each interval, even the last, has fewer than M labels
of mass **strictly greater** than η by continuity and minimality.

Keep every L-th internal boundary, with a common offset selected
uniformly from L choices for now. The resulting cells each have
at most L elementary intervals. Hence each cell is heavy for fewer
than LM labels. Compare all pairs of those labels. Summing incidences
over the cells costs at most LMn/d comparisons, since each label has
at most 1/d heavy cells.

Each label requests at most K tests of the form 'am I left of this
boundary?' at its group boundaries. For each boundary partition its
requesters into batches of D labels and one remainder of size < D.

**Full batch.** Compare all pairs in it. Let μ be the sum of these
labels' probabilities of lying to the left. Declare the first
round(μ) labels left. The actual count has mean μ and variance at
most D/4 by independence. Since both cuts are prefixes of the same
list, the expected number of wrong answers is at most √D/2 + 1/2.
Take D = ceil((K/d)²). All full batches together cost at most
KnD comparisons and dn expected wrong answers.

**Remainder.** Use the M witnesses of the elementary interval
immediately **before** this boundary. Exclude the requester itself
and use M−1 distinct witnesses. Compare the requester with all of
them. Count witnesses below it. The expected counts at the left
and right endpoints differ by at least (M−1)η. Use their midpoint
as cutoff. For a requester outside the interval, conditioning on
its weight leaves the witnesses independent. The chance of error
is at most exp(−(M−1)η²/2) by the bounded Bernoulli sum inequality.
Take M = 1 + ceil(2 ln(K/d)/η²). This costs at most KnM comparisons
and dn expected errors outside the test intervals.

An actual weight is in just one elementary interval. The probability
that its right endpoint is kept is at most 1/L. This pays for **all**
ambiguous remainder tests at once, even though the groups themselves
depend on the offset. Fix an offset with total expected ambiguous
count at most n/L by averaging. This choice needs no input weights.

Thus at most 3dn answers are wrong in expectation. Including rounding
gives at most 10dn expected bit errors. Use d = min(1/8, ε/10).
All comparisons in all three lists are fixed in advance. One crude
comparison bound for small ε is O(n ε⁻⁶ log(2/ε)).

## 3. Why the comparisons tolerate arbitrary moves

The split into full batches and remainders protects against one
unlucky witness affecting thousands of labels.

Delete the h moved labels from both orders. In a full batch with t
moved labels, the unchanged labels declared left form a prefix of
their common order. Its length can change by at most t. Summing
gives at most Kh changes among unmoved requesters. For remainders,
each label witnesses at most 1/η elementary intervals, by disjointness.
Each such interval serves fewer than D remainder requests. Thus at
most Dh/η additional answers on unmoved labels can change. The
within-cell comparisons between unmoved labels remain correct.

Discard the moved labels and every unmoved label whose group changed.
The two decoded orders agree on the rest. The two predictions differ
by at most 2(1+K+D/η)h bits, and the two true answers by at most 2h.
This proves the theorem pointwise relative to the clean prediction
error. It requires no independence from the adversary.

## 4. Which priors could still be hard?

Suppose a prior on permutations can be coupled to the order of
independent continuous keys with expected deletion distance o(n).
The theorem gives arbitrarily small constant error in one linear
batch, with the list chosen using only the reference law. In
particular if V ≥ αn in the [posterior formulation](POSTERIOR.md),
this batch earns Ω(n) gain by choosing ε < α/2. Conditional means
have no larger squared error than the binary decoder.

One sufficient condition is relative entropy o(n) from any such
product-induced **order law**. Lift the target order to numeric keys
by drawing from the reference law conditional on that order. This
preserves relative entropy. Couple coordinates sequentially, matching
each conditional target law maximally to its reference marginal.
The reference coordinates remain independent. Pinsker and the chain
rule give expected mismatches at most √(n KL/2) for KL in nats.
Deleting the mismatches suffices. The converse need not hold.

This is a necessary separation for hard priors. It gives no closure
under conditioning. [Exact repair from constant error](../repair/PREDICT.md)
needs fresh predictions on the resulting minors. The one-batch
theorem alone does not establish linear exact optimisation even
under the reference law. The grid construction and probability
bounds are written proofs.
