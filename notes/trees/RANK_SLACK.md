# One tree can tolerate extra rank

For a tree of subsets, the hull of a circuit is the smallest node
containing it. Say the hull has **slack k** if its rank is at most
the circuit rank plus k. Here rank is in the original matroid.

**Theorem.** If every circuit has slack at most k in a public tree,
exact minimum basis optimisation takes expected O(n log₂(2+k))
weight comparisons on every input. There is no depth bound. The
same conclusion holds with any fixed fractional load of local trees,
as defined below. Unweighted work is free.

At zero slack this gives the [tree cover result](TREE_SPANS.md).
At slack one even a single tree can handle unboundedly many
incompatible circuit flats through a single element. At the other
extreme the star with all labels as children works for every matroid
with k equal to rank minus the smallest circuit rank. The interesting
case is when smaller circuits can be handled much further down.

The following comparison lemma is the part for arbitrary matroids.
It allows the individual **edges** of a single fundamental circuit
to use different trees, even trees missing most of that circuit.

## A local test using distinct closure times

Use strict priorities with public tie breaking. Let G be the true
greedy minimum basis. Give each label x its **closure time** p(x),
the first prefix length at which x is spanned. For winners this is
their own position. For outsiders it is the position of the last
winner in their fundamental circuit, or zero for loops. Indeed each
prefix is spanned by its greedy winners, and a subset of G spans an
outsider exactly when it contains its fundamental support.

Fix a public rooted tree on m labels, possibly only part of the ground
set. A pair b in G, y outside G is eligible if

* b is exchangeable for y, and
* in their least common ancestor S, at most k **distinct** values
  p(z), z in S, are strictly above p(y).

**Lemma.** For any fixed δ > 0, deterministic Oδ(m log₂(2+k))
comparisons give a transcript that implies b < y for every eligible
pair outside an exceptional set of at most δm endpoints. One transcript
serves every choice of the matroid, with possibly different exceptions.
The algorithm sees neither G nor p.

Why does the rank condition suffice? The set of all labels with time
at most t is a flat. In a set S each successive distinct time above
t adds at least one rank to the portion of S seen so far, by choosing
one label at that time. Consequently

    #{p(z) > t : z in S} ≤ r(S) − r({z in S : p(z) ≤ t}),

where the left counts values. If S contains the fundamental circuit
of y, the subtracted rank at t = p(y) is at least the circuit rank.
The count can only decrease when passing to a smaller node.

## One cut for both kinds of endpoint

For any group A write q(A) for its (k+1)-st largest **distinct**
closure time, using zero when there are too few. This cut is monotone
under containment. Eligibility says q(S) ≤ p(y).

Use the [path decomposition and two pack partitions](TREE_PRICES.md#paths-and-their-inputs).
Briefly, equal floor-log-size edges form paths. Each path takes the
hanging groups as inputs, ordered by attachment from bottom to top.
Compare their representatives before merging the inputs into the
output for the next path. A desired pair meets at the path containing
its least common ancestor. Both attachments are at or below that node.

Merge the two smallest current groups repeatedly within each path.
For a merge of size s write j = floor(log₄ s). Fix a positive integer
J below. Leave packs singleton below J. At j ≥ J sort child packs by
representative and greedily concatenate consecutive packs up to size
2^j, separately keeping certified upper and lower representatives.
The following charges are only made at merges of band at least J.

* **Upper.** For the union A charge the at most k winners above q(A)
  and the one output pack, if any, straddling q(A) among the input
  upper representatives. Every surviving winner then has upper
  representative at most q(A). Indeed a singleton input is exact,
  and an earlier large merge had a weakly smaller cut.
* **Lower.** For each distinct time t in A with t ≥ q(A) charge
  the pack straddling t among the input lower representatives, if
  any. There are at most k+1 such times. Straddling means some inputs
  are at most t and others strictly above. For an eligible edge to
  y all merges carrying y up to its comparison path are inside S.
  Thus p(y) is one of the protected cuts at every such merge. The
  surviving lower representative stays strictly above p(y).

For each input key at attachment T on a path make the following hidden
forecast, needed only if it serves a surviving demand on this path.

* For an upper representative of winners from a large merge use q(T).
  For a singleton winner b use max(p(b),q(T)).
* For a lower representative use the largest p(y) demanded by its
  surviving outsiders here.

The first kind of key is at or below its forecast and the second
strictly above. There is no clash. A large upper representative is
at most q(T), whereas a demanded lower representative is strictly
above q(T). In a small input both partitions are singleton and the
roles are disjoint. For every desired pair the upper forecast is at
most the lower one, since p(b) ≤ p(y) and q(T) ≤ q(S) ≤ p(y) on
the winner side. Using the largest lower demand therefore suffices.

## Why the forecast descriptions stay short

Each active forecast a at attachment T satisfies a ≥ q(T) and is
either zero or an actual closure time in T. Colour it by the number
of distinct times in T strictly above a, between 0 and k inclusive.
Within each colour forecasts are nondecreasing in attachment order.
Indeed if an earlier value strictly exceeded a later one, that earlier
value itself and every time above it would count at the later
attachment. This is also valid inside a tie of attachments.

Use the [shared chain search](TREE_PRICES.md#a-chain-with-a-changing-comparison-budget)
with these changes. At a restart on M keys guess for each key a colour
or inactivity. Guess the cuts among those M keys in nondecreasing
order within each colour. There are at most

    (k+2)^M product_i binom(M + m_i, m_i)

choices for given colour counts m_i using the maximum product over
counts, since the first factor pays for all colourings. With l active
keys the product is at most binom((k+1)M+l,l), at most
binom((k+2)M,M). Thus including the ranks and gap trees of the
retained chain costs O(M log₂(2+k)) bits. Use a blank for inactivity.
Restriction to any prefix of processed bands preserves the colour order.

For clarity, records translate these cuts to slots of the retained
chain. Put a mark whenever running forecast mass exceeds total mass
divided by 2^B, then reset. Binary search the marked slots in O(B)
comparisons. Insert on a hit, and on an open gap miss boost records
forecasting inside that gap by 2^B. Mass at most doubles per key.
The retrospective gap-tree encoding in [Price chain](../prices/PRICE_CHAIN.md#2-the-rank-bill-is-linear-even-for-adaptive-retention)
keeps a truthful record alive. Thus at most O(M log₂(2+k)/B) of
its active forecasts are boosted. Charge both packs of those keys.
For every other active key we have either retained it or found a
chain key separating it from its forecast. The two links on the
ordered chain certify the desired comparison by transitivity.

## Accounting with variable k

Take 2^J between A(k+1) and 2A(k+1) for a large constant A depending
only on δ. Sort the maximal original subtrees of size below 4^J
outright. These are disjoint and cost O(m J) comparisons.
Skip the searches internal to those subtrees. All their output packs
are singleton. No small auxiliary merge needs to sort.

By the [merge count](TREE_PRICES.md#accounting-even-on-a-comb)
there are at most 24m/4^j merges of band j. Thus the exceptional
endpoints at large merges total at most

    Σ_{j≥J} (24m/4^j) [k + (k+2)2^j] = O(m/A).

At such a merge the children previously packed at large merges
supply O(2^j) representatives each, by the consecutive-pair size
bound. Sort these in O((j+1)2^j). Small children consist of
singletons. Each label enters a large merge as part of a small child
at most once, since group sizes never decrease. Sort each such child
in O(J) comparisons per label and merge its sorted list linearly.
This accounts for the possibly large transition at band J.

Combine **all** inputs of size below 4^J into one final search band
numbered −1, preserving their individual attachment positions. Use
band h = j−J for larger inputs of original band j. A leaf occurs in
at most one small input to a searched path, and in at most two input
groups per original large band. Consequently across all paths the
restart volumes M sum to O(m) at −1 and O(m/2^(J+h)) at h ≥ 0,
by the geometric tail for larger bands. Use

    B = ceil(A' (h+2)² log₂(2+k))

at each restart, with A' large depending only on δ. Each boosted
key costs at most two singleton labels at −1 or twice 2^(J+h)
labels otherwise. Thus boosted labels cost O(m/A') in total by
summability of inverse squares. Search comparisons sum to
Oδ(m log₂(2+k)). Choosing A and A' proves the lemma.

## Consequences for exact optimisation

Take local trees with nonnegative weights. Require each circuit to
be contained in a node with rank at most its own rank plus k in
trees of total weight at least one. Each label belongs to trees of
total weight at most a fixed K ≥ 1. The single-tree theorem uses K=1.

This property passes to minors. For contraction fix a basis B of the
contracted labels. A residual circuit C lifts to an original circuit
D inside B ∪ C containing C. In a covering node S the rank drops
by at least |B ∩ S| ≥ |D−C|, so the projected node has rank at
most |C|−1+k. Deletions just erase labels. We may suppress duplicate
nodes. Tree selection and all rank tests cost no weight comparisons.

Sample trees independently with probabilities min(1,8 times their
weight), using δ=1/(2048K). Each outsider's fundamental circuit is
missed with probability at most exp(−8). Every hit certifies all
its exchange comparisons away from the charged endpoints. The
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md) to the optimum
of any transcript extension therefore has expected size at most

    n exp(−8) + 8Knδ < n/96.

Expected tree volume is at most 8Kn. Use [fresh prediction and
repair](../repair/PREDICT.md) with complementation for dual calls. This gives
the claimed bound with constants depending on K. For arbitrary matroids this last argument is conditional.
The trees must be chosen before their searches, with any comparison
preparation charged. A different cheap cover for each hidden order
is insufficient. See the [peeling criterion](../interleavings/TREE_PEEL.md) and
[Lean proof](../../LinearMatroid/TreePeel.lean) for serving requests
from several orders on the same tree.

## A connected separation

In a vector space with basis e₀,e₁,…,e_t over the binary field take
e₀ and the pairs e_i, e_i+e₀ for 1 ≤ i ≤ t, then truncate to rank
three (t ≥ 3). Each triple through e₀ and a private pair is a
circuit flat. They are pairwise crossing and all contain e₀. Every
exact rank tree covering one needs that very triple. Thus fractional
load at e₀ is at least t for zero slack, whereas a single root
suffices with slack one.

For growing rank take many disjoint copies and truncate the sum by
one rank. The copies and root form the tree. All new circuits are
old independent sets of size the old total rank, so the root covers
them exactly. These circuits connect the copies, and the old triples
remain flats. This separates the cover conditions, without claiming
that the example itself requires a new algorithm.

[Lean](../../LinearMatroid/RankSlack.lean) checks the rank bill from the
flat property of closure times, monotonicity within a colour and the
large-pack role exclusion. The global search, packing and algorithm
are written proofs. Run `python3 -B scripts/check_rank_slack.py` for 2,010
binary instances checking the rank and sequence bounds. A second
elimination checks the ranks on either side of each claimed first
closure, and every support must reconstruct its column by XOR. The test
includes parallel pairs attaining k+1 and does not run the exponential
search.
