# One witness chain per label saves a logarithm

[Unsorted anchors](../packets/UNSORTED_ANCHORS.md) improve the sufficient bound
to O(n/log log n) by solving with repeated keys.

How much freedom does greedy still have after some comparisons?
Call a set W **shattered** if for each subset S of W there is a
compatible weight order whose greedy basis meets W in exactly S.
The largest size of such a set is the VC dimension of the possible
answers. No restriction is placed on what happens outside W.

**Sufficient condition for expected linear comparisons.** On each
n-label minor, on every input, spend expected O(n) comparisons to
bring the expected VC dimension down to O(n/log(2n)). This condition
implies exact Las Vegas optimisation in expected O(n) comparisons.
We do not yet know how to achieve the preparation for arbitrary matroids.

It even suffices to bound the number of new winners in any one
[independent batch](../batches/BATCH_DISTANCE.md) by that much in expectation
over preparation. This quantity D is the maximum over legal batches
after seeing the transcript. New winners in a batch form a shattered
set. Indeed, moving any subset of them earlier makes just that subset
win among them, by diminishing returns applied to the two endpoints.
Thus D is bounded by VC dimension and also by the [cut bounds](CUT_PRICES.md).
The previous sufficient cut bound was o(n/log²(2n)).

## Prediction theorem

Fix the input order a and comparison order P before the following
randomness. Use cheap-first priorities with public tie breaks. For
any k ≥ 0 and 0 ≤ m ≤ n, choose m distinct uniform anchors and sort
them. There is a predicted basis H with

    E |G(a) ∖ H| ≤ 2k D + 2n exp(−m(k+1)/n).

Only sorting the m anchors costs comparisons. The unweighted search
can be exponential. For k ≥ n the exponential term can be dropped.

**Why change the prediction?** To control the entire diameter we
previously hit all large intervals at once. For approximation it is
enough to miss few of n specific chains, one per endpoint. Their
identities depend on the unknown order. Picking an arbitrary reference
order after sampling could bias the estimate for that reference.
We will minimise an observable score instead.

## Score an extension

Given an extension u, look at the chains of k+1 labels ending at y
in the **original** P. If there is none, y contributes zero. Otherwise
choose one whose first label is latest in u. Denote its starting
position by s. Charge y one point if there is no sampled x with

    (x = y or x <ₚ y) and u(x) ≥ s.

Write B(u) for the sum. Positions can be any strictly increasing
integer numbering. Equivalently, charge y if some suffix of u contains
a chain of the required length ending at y but no sampled weak
predecessor of y. We use transitive closure throughout.

For fixed u a charge requires missing all k+1 labels of the chosen
chain. With samples drawn without replacement, each successive draw
conditional on previous misses has miss probability at most
1 − (k+1)/n whenever that conditioning is possible. Hence

    E B(a) ≤ n exp(−m(k+1)/n).

After sorting the sample choose b minimising B(b) among extensions
agreeing with the sampled order, and output H = G(b). The true order
is among the candidates, so B(b) ≤ B(a) **pointwise**. No probability
bound on a chain chosen adaptively is needed.

## Stop the paths early

Put a and b on a common integer timeline with equal positions for
corresponding anchors. For instance allocate n spare slots per gap.
Put c(x) = min(a(x),b(x)). From each start u = a,b run just k rounds
of the [simultaneous update](../batches/BATCH_DISTANCE.md#a-label-can-move-more-than-once),

    f₀ = u,     fᵢ₊₁(y) = max({c(y)} ∪ {fᵢ(x) | x <ₚ y}).

Break slot ties throughout by a single fixed extension of P. Both
paths preserve the anchor order in every mixture because anchors
never move. Thus the one-batch cap can even be computed on the
refined transcript Q, while the recurrence and scores still use P.

For any y not yet at c(y) after k rounds, the propagation lemma
gives a chain of k+1 ending at y with every label x satisfying

    c(x) ≤ c(y) < u(x).

No sampled weak predecessor of y can lie in this suffix of u, since
such an anchor z satisfies u(z) = c(z) ≤ c(y). Thus **every delayed
endpoint scores a point**. In going directly from the stopped order
to c, labels already in place can only gain predecessors, so only
delayed labels can be new winners. This last change need not be an
independent batch.

Each route to c gains at most kD + B(u) winners in total. Equal
basis sizes make the distance symmetric. The triangle inequality now
gives 2kD + 2B(a), as required. If using D(Q), take its expectation
in the prediction theorem. There is no independence requirement
between D(Q) and the score.

## Constants and exact optimisation

Let L = ⌈log₂(2n)⌉ and suppose E D ≤ Cn/L for some fixed C ≥ 1.
Take k = ⌊L/(100C)⌋ and m = min(n,⌈5n/(k+1)⌉). Sorting costs O(Cn).
If m = n the anchor order is already the answer to sorting.
Otherwise the expected number of missed winners is at most

    n/50 + 2n exp(−5) < n/24.

This is the error budget of [fresh prediction and repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
Use the preparation and predictor afresh on every recursive instance.
When relying on the refined cap, the hypothesis must hold for this
sample size, or for a smaller uniform sample coupled as a subset
(the legal batches only decrease under refinement).

The logarithmic obstruction to reducing the *diameter* in
[BATCH_DISTANCE.md](../batches/BATCH_DISTANCE.md#a-logarithm-survives-linear-preparation)
does not prove the factor log n in this sufficient condition is
necessary. The prediction theorem allows rare exceptionally long
chains and only measures the change in greedy winners.

## Checks

[WitnessAnchors.lean](../../LinearMatroid/WitnessAnchors.lean) proves the
fixed list outside the quantifier over samples, containment of delayed
endpoints, the bound on final gains, the deterministic prediction
inequality for aligned positive timestamps and a score no larger
than the true score, and the VC dimension implication. Its cap uses
P. Alignment by padding, choosing a minimiser, the extension to Q,
the sampling average and asymptotic consequences are written arguments.

[scripts/check_witness_anchors.py](../../scripts/check_witness_anchors.py) enumerates all
orders and samples for 42 six-label binary examples, tests delayed
endpoints from both directions, and checks the aggregate miss count
against the exact hypergeometric bound. It includes cases where
minimising the score changes the chosen extension.
