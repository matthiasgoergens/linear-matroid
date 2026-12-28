# Which late replies are really needed?

[Witness paths](WITNESS_CLOCK.md) avoid reconstructing the prefix
and save a logarithmic factor when a fixed fan minor is excluded.

[Rollback](ROLLBACK.md) described every recovered admission to the
causal decoder. We can replace that count by a minimum connectivity
cost. Only **winners** need to be reconstructed. A late reply matters
only if its outsider is needed to connect winners before a prediction.

Use exactly the same public algorithm. Break ties by batch order.
Write D for residual misses and A for recoveries as in rollback.
Define B below, with B ≤ A on every run. Failure of the square
repair budget now requires, across the prediction traversal,

    E D > 16384 n,       E B > 500000 E D.

This is a necessary condition, not a proof of the faster bound.

## A deadline for each block

Work in the hidden [closing plan](../general/SEAL.md#1-describe-the-hidden-partition).
For block i let sᵢ count anchors at or before its trigger. Its deadline
is the earliest **retirement batch** of any residual in block i or a
later block at this node. If none exists, omit the block. Deadlines
are nondecreasing. They are used by the encoder only.

Inside a block view each outsider as a hyperedge on its neighbours
among the block's winners. Start with the trigger's neighbours. A
hyperedge meeting the reached set can add all its remaining vertices.
The following hyperedges are free for this connectivity calculation.

* Triggers, anchors and geometric exceptions.
* Residuals, which already get tokens.
* Ordinary outsiders retired strictly before the deadline.

Let Bᵢ be the fewest additional hyperedges needed to reach all winners.
Take B to be the sum of these minima. Connectivity gives existence.
If a residual z giving the deadline has retirement threshold u and
public retirement time t, every additional y satisfies

    sᵢ ≤ s_block(z) < u ≤ t ≤ retirement time of y.

So y is a recovery. Its retirement **batch** is strictly later
than z's since they are different rows. Take a minimum set of
helpers in each block. Every selected helper must add a winner
in any generating sequence, or it could be omitted. In particular,
leaf outsiders never need helper tokens.

A convenient sufficient condition is that in each nonleaf call of
size m each relevant block has a connected generating set of at most
⌈log₂ m⌉² nontrigger outsiders, even ignoring timing. There are at most
m/⌈log₂ m⌉³ blocks. Thus B costs at most m/⌈log₂ m⌉ per call, summable
to O(n) with arbitrarily small constant by increasing the fixed
cutoff, just as for the header in [posterior probes](../general/POSTERIOR_FLOOD.md).
This condition permits unbounded numbers of leaf outsiders.

## The advice

Add the number of winners in each closed block to the header, using
⌈log₂(m+1)⌉ bits each. This has the same summable cost as sending
trigger positions. Enlarge the absolute cutoff to keep the original
expected header and exception allowance.

Mark the union of residuals and chosen helpers, without distinguishing
the two. Choose a generating sequence at each deadline using free and
selected hyperedges. Give each marked outsider y a token k_y equal to
the number of winners it newly adds, zero if unused. The sum of tokens
is at most m. A marked y has at least k_y + 1 own-block neighbours,
including a neighbour already reached when it was used. The unused
case follows from connectivity. Every neighbour of y is in its own
or an earlier block.

## A decoder that can stop safely

Before a batch for a marked y with threshold u, recompute from scratch.
Process successive blocks with sᵢ < u. Remove only winners of completed
blocks. Seed the current block with remaining trigger neighbours.
Repeatedly add all remaining neighbours of an outsider touching the
current reached set under these rules.

1. For a marked outsider, allow the addition if at most its token
   count of neighbours remain unreached, excluding removed winners.
2. For known triggers and geometric exceptions use their block
   indices. For anchors use their exact positions with exceptions
   taking precedence.
3. For any other outsider require a retirement already observed
   with threshold at most sᵢ.

Stop at saturation. Advance only if the number of reached winners
equals the header count. Force a yes to the pretest if all neighbours
of y have been covered by completed blocks. Otherwise leave the
reply to the public law. No deadline or future answer is consulted.

**Safety.** Given exact earlier winner sets, a reached winner in i
cannot touch an earlier outsider. A later marked outsider has at
least k_y + 1 neighbours in its own future block, so its rule cannot
fire while the reached set stays inside i. A later unmarked outsider
touching i crosses the trigger, hence has slot at least sᵢ, excluding
any report with threshold at most sᵢ. Every allowed addition therefore
stays inside i. The count check certifies equality. Since y has an
own-block neighbour, coverage implies s_block(y) < u and hence
slot(y) < u−1. A forced answer is always correct.

**Completeness at a residual.** Just before z retires, every block
through its own has reached its deadline and has sᵢ < u. In each
such block, every free ordinary unmarked outsider used in the
generating sequence has already reported at a threshold at most sᵢ.
A marked generator can fire once its predecessors have added their
winners, since at most its token count then remains. Extra additions
only help. Saturation therefore covers all the required blocks and
predicts z. Helpers never cause a forced reply because that would
make them residuals.

## Accounting

Use the [rollback likelihood argument](ROLLBACK.md#predict-precisely-the-residuals)
with this single mask and geometric tokens. The retrospective mask
for the final population search is unchanged. Writing expected counts
without E, we obtain

    2^20 D ≤ 8n + J + 2(D+B),
    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

[The same elimination](../../LinearMatroid/IntervalClient.lean) gives the
claim. In particular E B ≤ n suffices for the O(n H c) record
argument when it holds on the relevant record priors. No bound of
this kind is known here for arbitrary matroids.

[Lean](../../LinearMatroid/Deadline.lean) checks the token obstruction,
cardinality check, abstract closure safety and replay, and timing
inequality. The construction of the graph rules from the hidden
plan and the information argument remain written proofs.
[Tests](../../scripts/check_deadline.py) generate arbitrary legal retirement
thresholds on 5,000 random ordered bipartite graphs, minimise the
helper set by enumeration, and compare the decoder's predictions
to the exact residuals. They exercise deterministic implications
without claiming that the schedules arise from any posterior.
