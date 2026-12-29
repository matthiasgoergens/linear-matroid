# How far short prefix lists take us

[Deterministic retries](../entropy/BUCKET_RETRY.md) recover ordered buckets with unknown deletions and simultaneous guarantees for every correct partial proposal.

What can we buy with the [short descriptions of local prefixes](SLICE_MASKS.md)?
For every cut position j suppose a public list offers several guesses
for the set of the j cheapest labels. Even the lists for different j
need not be consistent. We charge only comparisons, breaking ties
publicly. Write C(d) for the largest optimal comparison rate per
label on matroids of size at most d. Use either deterministic worst
case or Las Vegas worst-input expectation throughout.

**Rate theorem.** For an integer d ≥ 1 allow an average of at most
2^d guesses per internal cut, and average Hamming error at most d
for the best guess at each cut. The worst rate for exact minimum
basis optimisation under this promise, over all input sizes, is

    Θ(1 + C(d)).                                              (1)

The upper bound needs only the lists and d. The lower bound already
holds with **one** of the two allowances set to zero (zero bits means
one guess), with the bounds imposed separately at every cut. The
matroids can be self-dual, partitionable into two bases and have linear
girth and cogirth. The size can be required to exceed any threshold.

Thus for every nondecreasing unbounded w(n), even arbitrarily slow,
a uniform linear bound with w(n) exact alternatives per cut is
equivalent to the general conjecture. The same holds for a single
guess per cut with w(n) errors. Bounded allowances give deterministic
linear comparisons. These are implications, not a superlinear lower
bound. The upper bound also allows code lengths in place of menu
sizes.

## Deterministically finding the buckets

First take an ordered partition proposal assigning labels to buckets
of size at most b. The order inside a bucket is unspecified. Give
such proposals nonnegative weights of total mass at most one. For a
correct proposal of mass p > 0, we can find the **exact** consecutive
sets of b cheapest, next b cheapest, and so on, with a possible short
last set, deterministically in

    O(n + log₂(1/p))                                         (2)

comparisons. No need to know p. Any requested offset for the grid
works. This removes randomisation in the zero-deletion case of
[bucket advice](../entropy/BUCKET_ADVICE.md).

Process labels by ID. Keep sorted pivots and unordered gaps between
them, including both exterior gaps. Upon inserting a label into a
gap of resulting size 2b+1, use deterministic linear selection to
make its median a pivot, with b labels in each new gap. Pivots
persist. After the first split every gap has at least b labels,
so there are at most n/(b+1) splits, costing O(n) in total.
A pivot pair has at least b labels strictly between. Thus **no
compatible proposal can put two pivots in the same bucket**.

Keep all proposals consistent with the certified order between
pivots and gaps. At the next insertion a proposal votes its full
weight for each gap compatible with the new label's bucket relative
to the pivots. There is one such gap, or two adjacent ones if the
bucket contains a pivot. Find a weighted median gap. Compare the
new label with its bounding pivots, using at most two comparisons.
On failure at most half the votes remain on the indicated side.
Continue with these votes until a hit, and filter proposals using
the certified order. On running out of votes finish by ordinary
search or sorting. This fallback preserves correctness off promise.

If there are k missed medians over the run, final mass is at most
2^(n−k), since doubling occurs only once per arrival. A correct
proposal survives throughout. Hence k ≤ n + log₂(1/p), besides at
most n hits. Each final gap has size at most 2b, so at most two
desired grid cuts fall strictly inside it. Select there in linear
total cost. This proves (2). Equivalently the weights may come
from any prefix code, adding weights of descriptions giving the
same proposal. Use finite rational weights, or round code lengths
up to integers and use powers of two.

### Misplaced labels

If deleting h labels makes a proposal of mass p correct, the
deterministic cost to learn the actual grid **including all h labels**
is at most

    O(n + log₂(1/p) + h log₂(1+n/b)).                        (3)

For the proof refine the proposal code by sending the deleted ID
mask and the mask of their true positions, each in n bits. Give
the true bucket of each deleted label in ceil(log₂ ceil(n/b)) bits.
Among the other labels, the true positions belonging to each proposal
bucket are now known as a set. If it has a surviving labels and its
position span contains g holes, it meets at most 2+g/b rounded up
true buckets since a ≤ b. Send the choice per survivor in fixed
width. The cost is O(a+g) since a ≤ b, and the spans are disjoint.
Skip empty buckets. Decode and discard invalid proposals. Applying
(2) gives (3), also for a subprobability menu by splitting each
weight across the refinement strings. Unlike the deletion guarantee
in BUCKET_ADVICE, this pays to put all outliers back.

## Prefixes to a single grid

At cut j in 1,…,n−1 take any codeword of length a_j for a proposed
set X_j, with e_j mistakes in symmetric difference from the actual
prefix P_j. Empty lists may instead be given a default codeword.
Use the same public code at each occurrence of a given cut. Put

    A = Σ_j a_j,      E = Σ_j e_j.

For any fixed 1 ≤ b ≤ n we obtain the exact b-grid deterministically
in

    O(n + (A+E)/b)                                           (4)

comparisons. Choose one residue class of cuts modulo b, sending its
index in ceil(log₂ b) bits. Send the codewords there. Estimate the
bucket of each label by the number of chosen cuts omitting it.
The true value uses P_j instead. Summing absolute errors over labels
gives at most the sum of e_j on these cuts, by the triangle
inequality. Send signed unary corrections in ID order. This describes
a correct proposal with at most b labels per bucket. The cheapest
residue class costs O(n+(A+E)/b) bits by averaging. The algorithm
uses (2) with all descriptions, without knowing which residue,
guesses or errors the proof selected. It can output the unshifted
grid directly. For finite lists one may truncate corrections at n.

With uniform codes of length ceil(log₂ list size), concavity of log
gives A ≤ (n−1)(d+1) under the list assumption in (1). Use b = min(d,n).
Optimise the resulting intervals separately, contracting all preceding
intervals and deleting later ones. Greedy splits exactly, so their
cost is at most n C(d). In the expected setting use fresh randomness
only in the interval solvers. For instance the [general rate](../general/PORTAL_FLOOD.md)
now uses log* d in place of log* n.

In distributional use take the prefix laws as codes, giving A in
expectation at most n plus the sum of individual prefix entropies.
The same argument works on the local problems of SLICE_MASKS. In
particular if their expected sum of maximum lengths is o(n), then
for any fixed K we can cut all blocks into K nearly equal parts
in O(n) expected comparisons with a leading constant independent
of K for sufficiently large n. Use K−1 fixed cut descriptions
per block and finish by (2), or use (4) at the local ceiling size
and refine any shifted boundaries by selection. The first argument
uses sizes differing by at most one. This also allows K to grow
slowly enough. It does not bound the lengths by a constant.

## Why the smaller problems remain necessary

Take any m ≤ d and an m-label matroid M of rate c. Use the
[shared padding construction](../structure/SHARED_PADDING.md) with t packets
M ⊕ M* and two end factors each of size k. Take k = 2tm, an even
integer. The total size is N = 6tm. Read factors consecutively,
the free end first, the rank-zero end last, and within each packet
read M then M*. Fix both end orders. Allow the 2t internal orders
to vary **independently**. The free product rank formula gives the
local greedy decisions verbatim. The [padding inequality](../lower-bounds/SHUFFLE_BARRIER.md)
gives λ(X) ≥ min(|X|, N−|X|, k) since the middle has size 2tm.
This forces independence and coindependence up to k labels.
Reversal of the factors with dualisation proves self-duality.
Splitting each factor equally by count gives two bases since the
unused rank k/2 before each packet covers its entire nullity m.

Only one m-label copy can be cut at any position, so at most
2^m possible prefixes suffice. Alternatively guess the preceding
whole copies and any fixed number of labels needed from the cut
copy. The symmetric difference is at most m. Moreover for **every
subset** of labels the induced orders have the same per-cut bounds,
since the public copy order survives restriction.

Use a least favourable distribution for M and the reversed law
for M*, independently in each copy. Finite minimax applies after
removing repeated comparisons. Against any deterministic correct
tree, fix the other orders. All comparisons except those inside the
chosen copy now have public answers. Its internal comparisons must
solve that copy on every order and hence have mean at least mc.
Sum over copies to obtain expected cost at least 2tmc. This lower
bound also holds for Las Vegas trees by averaging. In the deterministic
version an adversary in each copy answers to preserve its remaining
decision-tree depth minus one, forcing the sum of worst-case depths.
The prefix lists never depend on the private order of a copy.
A fixed pair with unknown order repeated independently gives the
constant lower bound when d is tiny (for d=1 use two alternatives
or permit an empty partial-copy guess with one omission).
Sending t to infinity allows any size threshold. This proves (1).

## Verification

[Lean](../../LinearMatroid/PrefixMenu.lean) checks the gap-size and split
invariant, pivot separation arithmetic, adjacent votes, weighted
median existence, the mass ledger, a cut averaging lemma and the
total correction inequality. The search composition, coding,
matroid argument and asymptotics are written proofs.
[The checker](../../scripts/check_prefix_menu.py) tests every order and bucket
size through eight labels with weighted competing proposals and
200 larger random cases. It uses sorting as a stand-in for median
selection and checks the exact grid, vote halving and survival.
