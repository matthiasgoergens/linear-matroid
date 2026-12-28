# Hidden intervals without a stopping test

**Update.** [Weighted gaps](CHECKPOINT.md) allow arbitrary direct
sum splits and component-specific scores in the same bound.

Take **any** ordered partition A into consecutive intervals of the
true weight order. There is no requirement on the matroid minors
inside the intervals. We can combine the short-description and
high-entropy bounds at different scales on different labels.

For a block B of size m contract everything earlier and restrict to
B. For each x in this minor, scan the other labels in order until x
is first spanned. Let y be the label causing this transition and
d the distance in ranks from x to y inside B. Define

    k_A(x) = ceil(log₂(m/d)).

Give loops and coloops score zero. Write K(A) for the sum of scores.
The scores refer to the actual order. We neither compute them nor
receive a bound on them.

**Pointwise theorem.** For any known subprobability weights w on
ordered partitions, one always correct randomised algorithm finds
the minimum basis in expected

    O(n + log₂(1/w(A)) + K(A))

comparisons on each input, simultaneously for every consecutive A
of positive mass. As usual only key comparisons are charged. The
algorithm can require enormous structural computation.

Thus a short description only has to get us to intervals where
typical stopping witnesses are far away on the local scale. A label
whose global witness lies outside its block contributes zero even
if the witness is immediately across the boundary. One may also
zero out every score in blocks belonging to a fixed minor-closed
class with a linear comparison solver, as explained below.

**Prior version.** Given any joint law of the order and A, the cost
averaged over that law is

    O(n + H(A) + E K(A)).

In particular one can replace E K(A) here by the expected sum of
the marginal entropy deficits inside the realised blocks

    E_A ∑_{B in A} [log₂(|B|!) − H(order inside B | A=a)],

where a is the realised value in the outer average. Apply the
[order entropy proof](../entropy/ORDER_ENTROPY.md) conditionally on A=a to the
fixed minor of each block. Its score q satisfies k ≤ 2q+2. No
independence across blocks is required. This removes the common size
requirement in [the bucket bound](../entropy/BUCKET_ADVICE.md). Even the
boundary positions can be hidden.

For example, encode an arbitrary stopped [forecast tree](FORECAST_CODE.md)
with L bits and take arbitrary, possibly correlated, uniform permutations
within its leaves conditional on the tree. The expected comparison
bound is O(n + E L). Leaf sizes and the entire tree may vary. The
pointwise result also applies when the internal orders are adversarial,
charging their actual K instead of an entropy deficit.

## Just one median step

Use the prior version first. Keep one posterior over the full input
and A throughout. At each call on a current minor do the following.

1. Start with an empty anchor chain. Run **one** insertion and cutting
   phase of [the bracket algorithm](BRACKET.md), using A projected onto
   the labels in this call. Include the stale-bracket checks. Assign
   every deferred label to its open piece. No test for passing blocks
   is performed.
2. Solve cut anchors as singletons. For each open piece take its
   interval minor in the current problem. Prune loops and coloops,
   recording the winners. If anything remains, partition the active
   labels at an exact median by linear selection. Decide that median
   and recurse on both sides, again with empty chains.

Each split uses restriction for the early part and contraction of
everything earlier for later parts. The sets are known before the
local calls. Greedy therefore proves correctness. Empty and singleton
calls are immediate. A comparison outside posterior support can trigger
a full sort. The algorithm never branches on actual purity.

Call an open piece *pure* if all its labels come from one original
block of A. Every descendant is then pure. Let V be expected total
call size, counting each fresh chain's input once. By the insertion
proof, repeated attempts after stale brackets have expected total
count at most 20V/19 including the initial attempts. Each informative
comparison still buys information about the original A. At the
current history the projection is determined by A and the known
labels, so the same information lower bound applies. All phases and
median steps together cost O(V + H(A)) in expectation.

At the time of each cut, before assignment comparisons, a deferred
label can enter at most two pieces. Each has a supporting bracket of
posterior failure probability at most .1. An interior anchor already
belongs to one such piece, since a step with an interior anchor spans
more than one gap. A unit step has no interior anchor. Thus the
expected total mass of mixed pieces is at most V/5. This uses the
posterior at the cut, never the posterior after seeing the assignments.

## Why the pure work sums

Track the global first spanning transition of x in the order without
x. Whenever x remains active, its original witness remains present.
Taking an interval just trims the prefix sequence at both ends,
contracting the omitted prefix. If this removes the transition then
x becomes a loop or coloop. Removing another loop or contracting
another coloop leaves the span predicate unchanged on the remaining
sets. Neither can cause the transition. This is the
[lazy pivot invariant](LAZY_PIVOTS.md), also valid for cuts made
before the median step.

Consequently an active x in a pure piece has its original witness
inside the same B, precisely the witness in the definition of k.
Distances are measured in B **before** pruning. Earlier pruning can
leave holes, so the present buffer length need not exceed d.

Within B give each pure active buffer depth t equal to its number
of pure median ancestors. At fixed t the spans in the original B
are disjoint. Indeed incomparable subcalls split in order, and two
nested active pure buffers have different depths. Each buffer has
at most m/2^t active labels, even if the first pure pieces arose at
different stages of the algorithm.

Group depths 2j and 2j+1. At either depth call a buffer far if its
original span length times 2^j is at least m. For each far buffer,
its active size times 2^j is at most its span. Thus the pair of
depths costs at most 2m/2^j in far visits. Summing gives 4m. Any
other visit to x has d·2^j < m, hence j < k_A(x). There are at
most 2k_A(x) such visits. Over all blocks, pure active volume is
at most 4n + 2K(A) pointwise.

Every non-root visit comes from a mixed piece or a pure active
buffer. In particular labels pruned at the start of a pure piece
need no further charge. Therefore

    V ≤ n + V/5 + 4n + 2 E K(A).

This proves the prior bound. For the pointwise version choose a
minimiser of surprise plus K on each order. Its entropy is at most
expected surprise. Mix in a full-support fallback and apply finite
minimax with the pointwise penalty subtracted, as in the
[bracket proof](BRACKET.md).

If a cheap minor-closed class is available, test each open piece
before pruning and solve members directly. In a pure piece, the
current minor is a minor of its original block minor. To see this,
the previous contractions outside the piece form an earlier prefix
and the deletions a later suffix, apart from pruned loops and
coloops. At the moment of pruning these can equally be contracted
or deleted without changing the remaining matroid. Choose the
operation matching their side of the original interval, and for
holes within it take the corresponding minor. Thus no pure median
work is needed in cheap blocks. The total extra solver cost is
linear in expectation since solved pieces are disjoint.

## Scope

[Lean](../../LinearMatroid/PureVolume.lean) proves the far-layer bound
from buffer capacities, the near-scale implication, the geometric
sum, the per-label depth count and the expected volume inequality
in common integer units. The witness, posterior and minimax arguments
and the passage from the algorithm to these counts are written proofs.

The general conjecture would follow if every prior on every matroid
admitted such an A with H(A) + E K(A) = O(n). This particular route
has a limitation even on easy matroids. Take disjoint parallel pairs,
put mates consecutively, and uniformly permute the pairs. A block
containing many intact pairs pays large scores. Making boundaries at
many pairs can disclose much of their order. Splitting the direct
sum first or using a cheap class resolves this example.
