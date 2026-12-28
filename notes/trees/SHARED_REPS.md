# Share representatives across fractional tree covers

[Sampling adaptive trees](ADAPTIVE_TREES.md) lets a tester spend
comparisons to discover rivals. A predictor uses O(log(2 + log* n))
tester runs and O(n) further expected comparisons at fixed accuracy
and width. Finding a universally effective tester remains open.

[Routing through gap prices](TREE_SLOTS.md) characterises exactly
which comparisons a tree can cover. Testing its cuts independently
can lose a logarithmic factor even on a matching.

[Testing disagreements on trees](TREE_PACKING.md) gives a single
posterior coupling on arbitrary matroids that hides inversions from
every fixed tree, even with extra true comparisons chosen in hindsight.

**Theorem.** The [fractional exchange-edge hypothesis](../rivals/RIVAL_BLOCKS.md#the-edge-hypothesis)
suffices for **expected linear comparisons** at constant width and
load, with no bound on how many trees cooperate on one target.
In fact, write n for the number of labels and assume only

    Σ_T w(T) |T| ≤ K n,        K ≥ 1.

Here |T| counts leaves. For directional triangular length ≤ k, k ≥ 1,
exact Las Vegas optimisation costs O(n log₂(2+kK)) expected weight
comparisons on every input. This improves the [last nonlocal rival](../rivals/RIVAL_BLOCKS.md)
bound and removes the factor K in [the rank-gap bound](NEAR_CIRCUITS.md).
Structural computation is free.

The danger in sampling trees is that one missed neighbour can spoil
an entire column. Instead we sample **where to move a representative**.
A move can fail in one tree while working in another. A representative
is a real label and can even come from outside the tree whose request
it helps prove.

## The simultaneous comparison problem

Fix the weighted trees on subsets of the labels, all public, and a
strict true order, with public tie breaking. After the comparisons
choose on each tree T a graph E_T of true inequalities on its leaves.
Across either direction of every edge cut require triangular length
at most k. That is, among any k+1 arcs xᵢ → yᵢ going across the cut
in that direction there is some arc xⱼ → yᵢ in E_T with j > i.

A pair is requested if trees including its arc have weight at least
one. The graphs may include extra arcs, and need not arise from a
matroid. For 0 < δ < 1 we will spend

    O(n log₂(2+kK/δ))

expected comparisons. There is a random budget Zmax of expectation
at most δn such that **for every** such choice of graphs we can
delete at most Zmax labels and all remaining requests follow by
transitivity. The deleted set can depend on the graphs. Neither the
graphs nor the set is supplied to the algorithm.

## What is compared

Use two global maps U and D on the original labels. Initially both
are the identity. Maintain certified links x ≤ U(x) and D(x) ≤ x
when finite. Missing values are +∞ for U and −∞ for D. Once missing
they stay missing. A key means a distinct finite image, irrespective
of how many labels use it.

Number stages from j=1 and put p=2^(j−1). Execute stages while
4p ≤ n. Use

    A = ⌈8 ln(256K/δ)⌉,       Lⱼ = A + 8j,
    C = ⌈4096 k K (A+8)/δ⌉,  tⱼ = C 8^j,
    qⱼ = ⌈256 K 2^j / δ⌉.

On each binary tree use [nested partitions](SIMULTANEOUS_PACKS.md#choosing-the-scales).
At each scale independently cut off residual subtrees as they reach
tⱼ leaves. Use the union of these cuts and all larger-scale cuts.
Thus blocks only grow, have fewer than 2tⱼ leaves, and there are at
most 8|T|/(7tⱼ) cut edges. Before stage one use singleton blocks.

**First compare.** For each ordered pair x,y first sharing a block
in trees of total weight at least 1/2 at this stage, compare U(x)
and D(y) if finite. This threshold counts all public trees in which
x and y now share a block, whether or not they carry the arc.

**Then move U.** Retain every old key used by more than 4p labels.
Also draw ⌊n/(4p)⌋ distinct keys uniformly from all old keys, or all
if fewer, and retain those too. For each label x with finite U(x),
draw qⱼ incident trees independently with replacement, proportionally
to weight. Skip the draws at zero incident weight. In each drawn
tree look at the block of x. Among the values

    U(z) retained,   U(z) ≥ U(x),   z in that block

take the least across all draws. This is the new U(x). Always include
U(x) itself if retained. An empty choice gives +∞. All updates use
the old map. Compare old keys with candidates and find minima so
the new links are certified. **Do not require U(z) to lie in the
block.** Only z has to lie there.

**Move D** independently by the reversed rule. Finally compare all
remaining finite keys globally. The algorithm performs none of the
charging operations below.

## Comparison bill

At the start of a stage each map has ≤ n/p keys. Heavy keys number
at most n/(4p), so afterwards each has ≤ n/(2p). Also the uniform
sample takes at least 1/8 of the keys unless it takes all, since
n/(4p) ≥ 1. At termination fewer than four keys per map remain.

The number of ordered pairs at the first step is O(Kntⱼ) by summing
block sizes against incidence weight and using the half-unit test.
Candidate filtering asks O(n qⱼ tⱼ) comparisons on the current keys.
For the minima one may ask all candidate pairs for each x, still
O(n(1+qⱼ tⱼ)²) requests. A batch of m specified pairs on N keys costs
O(N log₂(2+m/N)) expected comparisons by [set maxima](../../THEORY.md#verification-and-sampling)
on two-element sets. The answer to every requested comparison follows
from the transcript, since a reversal in a linear extension would give
the same execution with an incorrect answer. Use fresh randomness.

With N ≤ 2n/p the stage bill is O((n/p)(j + log₂(2+kK/δ))).
The geometric sum gives the asserted cost. Explicit enumeration,
sampling and processing all these requests could be expensive in RAM.

## Why the shared maps work

For analysis only, charge occurrences (T,x) at cost w(T). A charged
label is ignored in that tree forever. For each tree maintain the
following invariant on its live arcs between different blocks,

    U(x) < D(y)      for x → y in E_T.

It holds initially. Coarsening can only remove obligations. Consider
the upper pass first, with the lower map fixed. Make the following
two charges independently of any choice of graphs, counting overlaps
only once if desired.

1. **A better offer was missed.** At (T,x) with finite old U(x), form
   the local minimum in T by the same rule, even if T was not drawn.
   Charge if it is strictly better than the new global value. Conditional
   on the retained keys, a fresh draw beats the best of qⱼ draws with
   probability at most 1/(qⱼ+1). Among qⱼ+1 exchangeable draws at most
   one is strictly best. Multiplying by the incident weight at x and
   summing gives expected charge ≤ Kn/(qⱼ+1).
2. **A long gap in the sample.** In the block of x list the distinct
   finite old upper values starting at U(x), increasing. Charge if
   there are at least Lⱼ and the first Lⱼ include no retained key.
   Before the sample each list is fixed, so sampling without replacement
   gives expected charge ≤ Kn exp(−Lⱼ/8). Lists can overlap arbitrarily.

Now fix any permitted graphs. For each remaining source occurrence
violating the invariant after the move choose one live external
witness y and charge the source. Choose simultaneously. Write u for
the old map. We have

    u(x) < D(y) ≤ newU(x) ≤ local minimum in T.

Consequently fewer than Lⱼ distinct old upper keys in x's block lie
in [u(x), D(y)). Otherwise the second charge or a retained candidate
in that interval contradicts the display. Moreover u(x) was not
heavy, since retained keys do not move.

Assign each witness to the first oriented cut edge on its path out
of the block. For one such edge all sources are in the same block.
Keep one witness per distinct old key and order them by increasing
old key. Take positions 1, 1+Lⱼ, 1+2Lⱼ, … . If a later selected
source had an arc to an earlier selected target, the old invariant
would put the later key strictly below the earlier D(y). This would
give at least Lⱼ distinct keys in the forbidden interval. Hence
the subsequence is triangular. At most kLⱼ distinct old keys occur
and each accounts for at most 4p sources.

There are two directions per cut. Thus the third charge per upper
pass over all trees is bounded **pointwise**, uniformly in the graphs,
by

    2 · 8Kn/(7tⱼ) · k Lⱼ · 4p.

After charging, the invariant holds for the new U. Repeat for D by
transposing the graph and reversing the order. Reversing a triangular
list preserves its obstruction under transpose.

Sum the first two actual charges and the third numerical bound over
both passes and all stages to get W. For each pass the first two
expectations sum over stages to at most δn/256 each. For the third
use p=2^(j−1) and Σⱼ≥₁ (A+8j)4^(−j) ≤ A+8. In particular E W ≤ δn/4.
This bound remains valid for graphs chosen after the entire run.

## When is an arc certified?

Delete labels charged in trees of total weight at least 1/4, so at
most Zmax=4W labels are deleted. For a requested x → y avoiding
deletion, consider the first stage where their public co-block weight
reaches 1/2. **Before coarsening**, less than 1/2 of their unit cover
was internal. Less than another 1/2 is lost to charges at either
endpoint. Some live covering tree still had the arc external, so
U(x) < D(y) at the comparison step. The common maps make this one
comparison sufficient, even if the witnessing tree never puts the
pair together at that stage. The links give x ≤ U(x) < D(y) ≤ y.
If the threshold is never reached use the final global sort instead.

## Exact matroid optimisation

Use the hypothesis that for every basis G the tree graphs can be
chosen to cover all its fundamental exchanges. At the true minimum
basis these are true inequalities. Take δ=1/128. Greedy in any linear
extension of the transcript gives a prediction H missing at most
Zmax winners by [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching).
Every matched disagreement reverses a request and the pairs are
disjoint. Equivalently contract the deleted labels and count lost
rank. The n/96 [repair threshold](../repair/PREDICT.md) holds in expectation.

On a minor lift a basis to the original matroid by adjoining a basis
of the contractions and extending through deleted labels. Restrict
the tree graphs to surviving labels. Original exchanges among those
labels are precisely the minor exchanges, since any minor basis
spans the same set over the contractions. Induced restriction preserves
the width bound, and tree restriction inherits cuts. For a dual minor
use the corresponding primal minor with reversed order and complement.

At minor size m the total volume is still at most Kn. Use rate
O(log₂(2+kKn/m)) per label. At depth d of fresh repair there are at
most 3^d calls of expected total size at most nρ^d, ρ=31/32. Concavity
and monotonicity of m log₂(2+kKn/m), extended by zero, give expected
level cost at most

    O(n ρ^d log₂(2 + kK (3/ρ)^d)).

Summing gives O(n log₂(2+kK)). This is why even the per-label load
hypothesis can be dropped.

## Scope

[Hidden translations](../rivals/RIVAL_SHIFTS.md) still obstruct a universal
fixed family. Its counting proof uses only total volume on the target
labels, which is at most 12Kr on that example, changing constants.
The algorithm can choose trees after any preliminary comparisons.
For prediction on a given instance it even suffices that, for each
possible extension, **one feasible inversion matching** against the
true answer has all but εn of its pairs covered by admissible graphs
of true inequalities. These graphs may depend on both orders and use
extra true arcs. This adds εn to the miss bound. Use smaller δ and
ε with δ+ε ≤ 1/96 and require fresh preparations on recursive calls.
Finding such preparations universally remains open.

[Lean](../../LinearMatroid/SharedReps.lean) checks the surviving weight,
strict-best uniqueness, local interval and thinning arguments and
retention arithmetic. The probabilistic argument, graph construction
and recursion above are written proofs. [Stress tests](../../scripts/check_shared_reps.py)
use tiny samples and irregular partitions to exercise all three
charges and check transitive certificates, without testing the cost
of the batched comparison implementation.
