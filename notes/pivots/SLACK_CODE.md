# Locate many pivots using the slack of the cuts alone

[Many adaptive pivots](PIVOT_ESCAPE.md) catch few threshold partners on a hard prior, even without a total slack hypothesis.

[Refinement histories](REFINEMENT_HISTORY.md) show that adjacent greedy answers can change n(L+1)/2 bits in total on a balanced tree of depth L, even for binary matroids.

The [rank forecast](PREFIX_FORECAST.md) pays the independent rounding
deficit once per pivot. We can dispense with it on the hypothetical
hard priors of [local records](../prediction/LOCAL_RECORD.md), up to a
small charge per binary level. This is a deterministic **pointwise**
comparison bound derived from a distributional obstruction.

Let p be the membership marginals of a known prior on a matroid with
n ≥ 1 labels. Use strict priorities, and set f(A) = r(A) − p(A).
Write R(b) for the general optimal expected comparison rate up to b
labels. Fix b ≥ 1. Suppose there is no prediction on any nonempty
set of P labels, using disjoint ordinary matroid solves of size ≤ b
on those labels, with expected Hamming error ≤ P/64 there. Only the
actual law of the order is used to measure this error.

This hypothesis holds on the local record at price a whenever
a R(b) ≤ 1/10. Otherwise solve the blocks at their exact rate and
force the P guesses. The local charge would require

    0.1735 P ≤ 0.1 P + 2.001 P/64,

which is impossible even for a single label. If rates diverge,
b can grow as a tower of twos of height floor(√(1/a)) by
[the general bound](../general/FUTURE_TREES.md).

**Theorem.** Choose any k pivot labels before comparing keys. Sort
them and locate every other label among them. Let S sum f over the
k actual strict prefixes just before the pivots. For some absolute
γ > 0 the deterministic comparison cost is

    O(n log₂(2 + S/n) + n b^(−γ) log₂(k+1)).                  (1)

The same bound gives exact multiselection at k prescribed equally
spaced cuts, with S evaluated at those cuts. For instance we can
handle log₂(k+1) ≤ b^γ with S = O(n) in linear comparisons. The
prior is design information. The bound holds even on orders outside
its support and the tree does not receive S. We only claim existence
of comparison trees with free structural searches.

## All low-slack families in all intervals

Fix disjoint sets P,U, writing m = |U| > 0. For each s ≥ 0 consider

    F(s) = {X ⊆ U : f(P ∪ X) ≤ s}.

A set of d labels is shattered if every one of its subsets occurs as
a trace of some X in F(s). We claim, simultaneously in P,U,s, that

    d ≤ C s + C m b^(−2γ).                                   (2)

To see this, for d > 0 generate a synthetic mask by flipping d fair
coins and completing their pattern to P ∪ X in the family. Its mean
slack is ≤ s and each designated bit has Bayes error 1/2 given all
previous designated bits. If s ≤ c d, [growing balls](../channels/GROWING_BALLS.md)
with δ = 1/32 predict at least d/2 labels with the required accuracy.
The blocks have size at most (2m/d)^C for an absolute C. Indeed in
round j their size is capped at 2^j, while the population is at least
ρ^j d/2 for fixed ρ > 1. The population never exceeds **m**, even
when the theorem is applied on the entire original ground set.
Deterministic coordinates have zero vector also after every restart
and stay outside all the balls. Thus some block must exceed b.
Rearrange, taking 2γ ≤ 1/C. This proves (2).

This localisation matters. P can change at every node and U can
shrink. There is no need to establish that the conditional prior on
a child is itself a record. The synthetic masks are tested against
the original winner law throughout.

## Compress simultaneously at every price

For any real function g on the m-bit cube there is a permutation
of the cube sending each input x to a word whose support is
shattered by {y : g(y) ≤ g(x)}. Here is a constructive form of
the counting argument behind Sauer's lemma.

Pair inputs by their common tail. Output a first bit indicating
whether the input costs less or more in its pair, breaking ties
publicly. In the cheaper branch recursively encode tails under
the minimum cost of the two lifts. In the dearer branch use the
maximum cost. This is invertible. Any pattern on the recursively
shattered coordinates can be lifted in the cheap branch by taking
the cheaper lift. In the dear branch **both** lifts fit the budget,
so the first coordinate can be shattered as well.

Apply this to g(X) = f(P ∪ X). By (2) the codeword has weight
≤ C f(P ∪ X) + C m b^(−2γ). No threshold or weight field has to
be sent. [Lean](../../LinearMatroid/SlackCode.lean) proves the injection
and shattering together for rational costs. Ranking distinct costs
by integers suffices even for real p.

## A shifted tree pays once per cut

Encode an assignment to k+1 consecutive slots. A boundary j has
prefix A_j, the labels in earlier slots. Put the slots in a power
of two N ≥ k+1, N < 2(k+1), then shift them by a uniform offset
in 0,…,N−1 inside 2N slots, padding by empty slots. Bisect the
padded interval down to individual slots. At each node the decoder
already knows P, all labels in earlier slots, and U, the labels in
the node. The split is a subset of U with cost exactly f(A_j) at
its middle boundary. Padded boundaries cost zero.

Fix a public integer h between zero and the tree height. Send the
bottom h levels literally, at most hn bits total. At remaining
height h+j+1 above the leaves, j ≥ 0, give the compressed word
independent bit probabilities of one

    z = max(2^(−j−1), b^(−γ)/2).

The conditional negative log probability of the split is at most

    O((j+1) f(A_j') + m 2^(−j) + m b^(−γ)),

where j' denotes its boundary index. Indeed the cost per one is at
most j+1 and at most 1+γ log₂ b, and a zero costs O(z). The latter
bound on ones absorbs the factor log b multiplying b^(−2γ).
Multiply probabilities down the tree. Every node at a level uses
disjoint labels, so the last two terms sum over all nodes to
O(n + n b^(−γ) log₂(k+1)).

A particular original cut occurs at this height with probability
2^(−h−j−1) if the period 2^(h+j+1) divides N, and at most twice
that for the root. Thus its expected coefficient is O(2^(−h))
by summing (j+1)/2^(j+1). There is an offset giving total cost

    O(n(1+h) + 2^(−h) S + n b^(−γ) log₂(k+1)).

Mix uniformly over all offsets and h, losing O(log₂(k+2)) bits.
Take h = ceil(log₂(1+S/n)), which fits since S ≤ kn.
This proves the claimed negative log mass. The random shift is
only used in assigning masses to proposals.

For pivots retain only assignments with no pivot in the first
slot and exactly one in each subsequent slot. Each pivot begins
its slot. Insert pivots first, then classify the other labels by
[weighted median search](FORECAST_CODE.md#2-use-the-code-without-receiving-it)
using these masses. For cuts by count use the deterministic
[bucket algorithm](PREFIX_MENU.md#deterministically-finding-the-buckets).
Both conversions give (1).

## Remaining gap

[Sampling traces](TRACE_SLACK.md) improves the single-cut estimate below to O(na log²(2/a)) for fixed pivots and prescribed ranks.

This gives a choice between an accurate local prediction somewhere
and a short joint code for low-slack cuts. It does not give a bound
on S on arbitrary inputs. On a local record, any one genuine prefix
found by linear selection has expected slack O(n√a) by Cauchy–Schwarz
and the posterior movement bound. Summing this separately for k
cuts spends that allowance k times. Obtaining useful cuts with low
**total** slack, or replacing that sum by a smaller charge for
overlapping errors, remains open. Even identifying many cuts can
leave large unsolved intervals.

## Replacing many cut slacks by one disagreement per layer

Here is a second bound when the same missing winner persists across
many cuts. Use a fixed balanced binary tree of depth L = ceil(log₂(k+1))
on the slots, padding on the right. For a **fixed assignment** draw
a fresh order from the design prior. Let Y_j be greedy after stably
grouping that draw by the depth-j nodes in left-to-right order.
Thus Y₀ = G, the greedy answer on the fresh draw. Write

    D_j = E |Y_j △ G|,       D = Σ_{j=1}^L D_j.

In particular, do not condition the fresh draw on agreeing with the
assignment. The same comparison problems as in (1) cost at most

    O(n + nL b^(−γ) + D log₂(2+nL/D)),                         (3)

interpreting the last term as zero at D = 0. One search can have
the better of both bounds by mixing their proposal masses equally.

At a node U of size m with earlier labels P, take N = (M/P)|U.
Its greedy answer J on the fresh draw is exactly the part of Y_j
in U. Let e = E |J △ (G ∩ U)|. For a proposed left half X put

    g(X) = r_N(X) − E |J ∩ X|.

The VC bound (2) on this node now holds with s replaced by s+e
for the sublevel sets of g. Indeed for d shattered coordinates
and s ≤ c d apply growing balls inside N with δ = 1/64. If all
blocks have size ≤ b, we predict at least d/2 labels with at most
1/128 expected error per predicted label against J. Against G the
extra expected error is at most e. Thus d ≤ 256e would be necessary,
since otherwise we violate the opening hypothesis. For a larger
block the same population bound applies, reducing γ if needed.

The sum of the e charges at depth j is D_j. Promoting X stably
inside N gains exactly r_N(X) − |J ∩ X| winners in X and loses that
many in its complement. Hence at a whole layer

    2 Σ_nodes g(X) = E |Y_{j+1} △ Y_j| ≤ D_j + D_{j+1}.

Both charges are computable from each local split and its ancestors.
Compress each split by g as before. The resulting nL-bit word has
at most O(D + nL b^(−2γ)) ones. Empty nodes cost nothing. Encode
the number of ones and the index among words of that weight. The
binomial bound gives (3) since log₂(nL+1) = O(n) for k ≤ n.
No shifted tree is needed here.

For a simple check on the two charges, take t parallel pairs whose
two ends go in the first and last slots. Let the last ends win in
the design order. Fill intermediate slots with loops. Each pair
contributes one unit to **every** internal boundary slack, yet
contributes just two to each D_j. Thus the raw totals are kt and
2Lt respectively. This example illustrates the accounting only.
The opening hardness hypothesis fails on a direct sum of pairs.

[Lean](../../LinearMatroid/SlackCode.lean) checks compression, the
geometric coefficient, and arithmetic for the prediction and layer
bounds. The growing-ball argument, rank identities and conversion
to comparison trees in this note are written proofs.
