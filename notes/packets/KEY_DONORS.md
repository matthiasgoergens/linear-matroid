# Pay for conflicting keys once across their entire bundles

[Gap capacity](GAP_CAPACITY.md) bounds the number of incoming keys by contraction ranks and reduces the block term under a local rank condition.

A regrouping of the matroid can put many labels under a single price.
In [paired delay](PAIRED_DELAY.md#4-one-family-of-imperfect-overlapping-cutoffs)
we protected witnesses by colouring individual labels. If a donor has
a thousand troublesome predecessors all in the same bundle, one
random choice can avoid all thousand. The difficulty is that two
labels in that bundle may need different witnesses.

## Result

Use the [one-sided cutoff hypothesis](DOWNSET_REPLAY.md#result).
There are n labels, an initial partial order P and g public blocks.
Each label lies in at most d blocks, d fixed and at least one. In
each extension of P the greedy minimum basis differs in at most e
membership bits from the labels passing a cheap prefix in **every**
incident block. Prefixes and errors can depend on the extension.

For H = 1 + log* n and any fixed η > 0, exact optimisation takes

    O_{d,η}(n + g H^(2+η) + e H^(1+η))

expected comparisons on every input. In particular a linear cost
preparation on the original matroid giving g = O(n/H^(2+η)) and
e = O(n/H^(1+η)) would suffice for the general linear conjecture.
No reverse family or hypothesis on arbitrary minors is needed.
We have no general construction of this preparation.

The improvement is in the tolerance for changing exceptions. Even
one mistake can overlap the witnesses for many different possible
orders. We bound how many false predictions can be made to appear
in a common order.

## Give every anchor its entire bundle

Use the [paired recursion](PAIRED_DELAY.md#3-a-sufficient-condition-without-an-anchor-sorting-bill)
with ambient N = n + g H^(2+η) + e H^(1+η), m current keys,
b = N/m, σ = min(1/20,η/20) and stopping scale B = H^(1+2σ).
As there, take λ small enough that 3 λ^σ ≤ 1/2 and ρ = λ/4.
Below b = B we need at most λm/4 expected compulsory keys and
expected diameter at most ρλm/4 among legal orders agreeing with
the actual order of those keys. Diameter counts differing labels.
The preparation may use expected O(m b^(1−σ)) comparisons.

Choose a large constant C. As before learn consecutive chunks
of size ceil(s/K) in each block of size s, K = ceil(C b), with
a possibly short last chunk. Give each noninitial chunk a release
in the gap just after the previous chunk maximum. Use positive
even true label positions w, with odd gaps. The repeated-key
[selection bound](DOWNSET_REPLAY.md#3-propose-on-repeated-keys)
costs expected O(m log₂(2+b)) comparisons.

Let A contain all keys supplying these releases and independently
include each other key at constant rate p = λ/8. Now give **every**
label of **every** key of A its own true time as a release. This
includes all the other labels in a chunk maximum's key. We have

    E |A| ≤ K g + p m ≤ λm/4

for large H since g b/m ≤ B²/H^(2+η) tends to zero.
Take maximum releases over weak P-predecessors, with default
zero, to obtain t. Thus t ≤ w and t is exact on A. Fix public
topological ties. For any legal order agreeing on A the proxy
scan by t is the same, so its basis W is common to all of them.

For each y record the **set of keys**

    F(y) = {key(z) : z ≤_P y and w(z) > t(y)}.

For each key represented in this downset consider just its last
downset label. If the key is in A that label supplies a release.
Hence in descending true order of the representatives the
offending keys stop before the first anchor. In particular

    E |F(y)| ≤ 1/p,       Pr[|F(y)| > l] ≤ exp(−p l).

Find the clock suppliers by batched maxima and these sets by
[sparse reporting](../batches/CELL_SPAN.md). Resolve equal-key
requests by public offsets and collapse repeated directed key
pairs. At most Σ_y |F(y)| distinct requests are true. The two
batches cost expected O(m log₂(2+b)) comparisons since n ≤ bm.
Log the comparisons so the sets are common to all remaining
orders. For l = ceil(ln(C b)/p), call y heavy if |F(y)| > l.
The expected number of heavy labels is at most n/(C b).

## Sample keys, then veto individual labels

Fix a remaining order with basis G. Match W members in each
block to distinct later-chunk W members as in the
[queue argument](PAIRED_DELAY.md#uniform-diameter-once-the-anchors-agree).
At most the maximum chunk size in that block goes unmatched.
Drop any target with a missing or heavy donor. This drops at most

    d n/K + g + d · #heavy

labels. Restrict the remaining targets to W − G. For each such x
let J(x) be the union of F(y) over its assigned donors y. Then

    |J(x)| ≤ d l,          key(x) ∉ J(x).

The second assertion matters. A false winner must have t(x) < w(x)
by diminishing returns, so its key is outside A. Each donor y has
w(x) < t(y) by the chunk markers. If some z of x's key had
t(y) < w(z), the clock t(y) would lie strictly inside that key.
Every positive clock is an anchor position or the gap immediately
after one, so this would put x's key in A. This is why we give
the whole marker key exact releases.

For analysis only, independently mark each key with probability
1/D, where D = 2 d l + 1. Select x if its key is marked and
no key of J(x) is marked. Conditional on marking its own key,
the chance of any veto is at most d l/D. Thus every target is
selected with probability at least 1/(2D), regardless of how
many other targets use the same key. Do **not** require all the
targets of a marked key to pass their veto tests together.

Raise just the selected labels to their true times and propagate
along P. The cutoff hypothesis applies to this order of individual
labels, even if it splits bundles. Every assigned donor of every
selected label keeps its time, since any raised predecessor that
could move it would have had a marked key in the veto list. By
[simultaneous transfer](BLOCK_REPLAY.md#why-the-proposals-can-be-reused),
each selected label still loses, each assigned donor still wins
and the label precedes its donors. A selected label passing all
cutoffs is itself an error. Otherwise charge a winning donor in
a failed block. A donor can be used at most d times and cannot
also be a selected loser. At most d e labels are selected on
every marking. Taking expectations yields the uniform bound

    |W − G| ≤ d n/K + g + d · #heavy + 2 D d e.

The right side is independent of the remaining order. Four times
it bounds the Hamming diameter, by equal basis sizes and the
triangle inequality through W. The first and third terms have
expectation O_d(m/C). For the error term we now have

    e log₂(2+b)/m ≤ B log₂(2+B)/H^(1+η) = o(1).

Choosing C large and then H large proves the required diameter.
For b ≥ B or bounded H the [grouped solver](../repair/HYBRID_PASSES.md)
fits the potential exactly as in paired delay. This proves the
comparison bound. The algorithm need never construct W, G, the
matching or the random marking during preparation.

## Remaining cost and formal scope

The g term still pays for up to K markers per block. The
[adaptive pilot bound](ADAPTIVE_DELAY.md) would let us *describe*
a small number of choices per block cheaply. We have not proved
that such choices give sufficiently small disagreement. The
argument here works with a fixed preparation before the paired
sample.

[KeyDonors.lean](../../LinearMatroid/KeyDonors.lean) proves the
strict clock inequality for a false winner, the exclusion of
its own key under the clock separation property, simultaneous
protection under the veto rule and the finite sampling bound
from a uniform charge on all markings. It uses the existing
[union bound](../../LinearMatroid/ReceiptCut.lean).
[BlockReplay.lean](../../LinearMatroid/BlockReplay.lean) proves
the transfer and individual cutoff implications. The construction
of the lists, the multiplicity accounting and the recursive cost
analysis remain written proofs.
