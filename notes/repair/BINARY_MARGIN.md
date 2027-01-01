# Switch direction after every test

[A cycle obstruction](../lower-bounds/CIRCUIT_SUFFIX.md) forces quadratic volume for the strict-majority circuit rule even on binary inputs.

The [circuit test](BINARY_TESTS.md) certifies a loser. On the
dual with the order reversed it certifies a winner, since the
dual counts are q minus the primal counts. A loser can be deleted
and a winner contracted. On binary orders these operations preserve
the answer on the remaining keys. We may test whichever direction
is cheaper in the new minor, even alternating at every step.

How fragile is that rule? A mistaken contraction can evict winners
and a mistaken deletion can reinstate losers. Nevertheless a strict
margin gives a bound independent of the number of steps.

## A fixed target for a changing optimum

Take m groups of q labels each. Let x be the original greedy counts,
T the nearest endpoints (0 or q, ties arbitrary), and

    k = ‖x − T‖₁ = Σ min(xᵢ,q−xᵢ).

At any stage take a batch of commitments to endpoints. Contract
the groups called winners and delete the groups called losers.
Let dᵢ be the distance from the chosen endpoint to the greedy count
in the **current minor before the batch**. Suppose each commitment
has 2dᵢ ≤ q−g for some g > 0. This can be certified by a circuit
test with marginal cap (q−g)/2 in either direction. We need never
compute the counts or T.

After any number of batches, write P for the distance from the
current counts to the original targets on the remaining keys.
Let h count all commitments so far disagreeing with T. Then

    P + gh ≤ k.                                                (1)

In particular if k < g we always choose the original majority.
If the process finishes, the forecast y satisfies

    ‖x − y‖₁ ≤ (1 + q/g) k.

For instance a one-third cap gives error at most 4k. If every
reachable nonterminal minor has a test of this strength in either
direction with volume at most L times its number of rejections,
total ordinary volume is at most Lm. Existence of such tests is
an extra hypothesis. For exact binary inputs the weaker cap q−1
already suffices by induction, with no noise guarantee needed.

**Proof.** The [batch spill bound](../prediction/BATCH_SPILL.md)
says that the counts of untouched groups change by at most Σdᵢ
in total absolute distance. Indeed the number of incorrectly
forced labels is exactly this sum and aggregating into counts can
only reduce the change. A commitment agreeing with T removes dᵢ
from the potential. One disagreeing removes q−dᵢ. After paying
for spill the latter still saves q−2dᵢ ≥ g. Sum over batches.
Finally use the triangle inequality through T.

The proof even allows exceptions. For arbitrary caps add
Σ max(0,2dᵢ+g−q) to the right side of (1), summed over all
commitments. This permits occasional weak tests when their
total excess is small.

## At a tie one unit can travel the whole path

Take a path on m ≥ 2 keys numbered from 1. Each edge is a separate
rank-one pair with one label at each end. Add a private coloop at
key 1. At key m add a private coloop if m is even and a loop if
m is odd. Now q = 2. Put even keys before odd keys. Each even
key wins both labels, each odd key other than 1 wins neither,
and key 1 wins just its coloop. Thus k = 1.

Process keys in index order. Contract odd keys and delete even
keys. At an odd key the left label is now a coloop (initially
private, subsequently freed by deletion), so contracting costs
at most one mistake in the current minor. At an even key the
left label is a loop after the previous contraction, so deleting
costs at most one. These are public singleton tests in the dual
and primal respectively. The last private label respects the
same bounds. Every commitment is a tie, yet the final absolute
error is 2m−1. Thus allowing either endpoint at half invalidates
any constant-times-k guarantee for unrestricted switching.
The [agreeing-row method](BINARY_ROWS.md) remains available on
this family. The failure concerns this local rule.

[Lean](../../LinearMatroid/BinaryMargin.lean) checks (1) for
single-key runs given the spill and potential updates, the error
bound and the small-noise corollary. The mixed-batch proof above
uses the separate [spill identity](../../LinearMatroid/BatchSpill.lean).
