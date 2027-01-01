# Paying for the order by the size of each closed block

[Private quota rows](../ideals/RUN_PACKING.md) bound the depth by the maximum number of runs in a column of any ordered upper-quota presentation.

[Critical layers](../cuts/CRITICAL_LAYERS.md) force almost all labels into repeated hard summands of nearly uniform density if linearity fails.

[Charging average visits](../general/PACKED_FUTURE.md) gives exact expected
O(n H log₂(2H)) comparisons for H = 1 + packing depth. The predictor
can use the maximum average number of active visits over legal trees.

[Recovering trigger order](../general/PORTAL_FLOOD.md) improves the bound at
packing depth h to O(n H log₂²(2H)) for H = 1+h. Prediction is
deterministic. Exact optimisation uses randomised repair.

**Theorem.** The expected number of comparisons for exact optimisation
on any n-element matroid is

    O(n (1+h)²),

where h is the depth of a recursively defined obstruction below.
Always h ≤ log* n. This refines [closing components](../general/SEAL.md).
The depth can stay bounded for arbitrarily large inputs. Computing
it may entail exhaustive unweighted searches. The predictor is
deterministic and the final repair is Las Vegas.

The point is to combine two ways of breaking up a problem. We can
ignore a little connectivity without looking at the weights. Where
that fails we pay comparisons to find an ordered split. To obstruct
both methods at the next level, a matroid must hide **many smaller
obstructions together in one direct-sum minor**, even after allowing
a partition of low connectivity.

[A laminar construction](PACKING_LAMINAR.md) reaches all levels
with the default base case despite having a linear algorithm.

## The obstruction

All sizes count labels. Start with level 0 consisting of all connected
matroids of size at least 2048. This cutoff only simplifies constants.
One may omit any family with a uniform deterministic linear comparison
solver from level 0, omitting its duals too.

Say a matroid contains a **packing at level j** if it has a minor

    N₁ ⊕ … ⊕ Nₜ,     each Nᵢ at level j,     ∑ᵢ 2^(−|Nᵢ|) > 1.

Summands can differ. The minor must realise them simultaneously.
For a partition of M let K be the maximum, over unions A of blocks,
of r(A)+r(E−A)−r(E). Include the one-block partition.

A connected m-label matroid is **at level j+1** if the following holds.
Delete and contract any q labels and partition the remaining minor
L in any way with q + K ≤ m/(2048·2^j), measuring K in L. Then
some block U must support a packing at level j.
Here support means there is a minor of L with ground contained in U
that contains the packing. In particular deletion and contraction
outside U are both permitted. The definition is invariant under
duality by the connectivity formula and minor duality.

Let h be the least j such that no minor of the input is at level j.
This also works on all recursive minors and their duals. Write
s₀ = 2048 and s_{j+1} = sⱼ (2^sⱼ + 1). Every level-j member has
at least sⱼ labels. Indeed the one-block partition with q = 0 requires a packing
at the previous level. Each summand contributes at most 2^(−s)
at the previous size bound s, so at least 2^s + 1 are needed.
In particular sⱼ ≥ 2048·2^j and the bound on h follows by comparison
with the binary power towers starting at 1.

## Ordering unequal blocks

Suppose the current instance contains no packing at level j.
Use the hidden construction of [Sections 1–3](../general/SEAL.md#1-describe-the-hidden-partition).
Start with the true winners. Insert outsiders in increasing order,
joining their still present neighbours. Close the new component
exactly when its projection at the true basis is at level j.

Every terminal component and every component left after deleting
a trigger from its own projected block is outside level j. This
uses the invariant on the components just before arrival and
composition of projections. No closure property of level j is
required. A triggered block has size at least sⱼ.

Send the basis, forest degrees and trigger mask as before. The
decoder knows the blocks and the directed crossing graph. At any
point in reconstructing the closing order, consider the currently
available minima among remaining closed blocks. There are no arrows
between them. Projecting onto their union therefore gives the direct
sum of their projections, a minor of the current instance. Hence

    ∑ available U  2^(−|U|) ≤ 1.

So the number of possible orders is at most 2^m on m labels.
Indeed if the remaining closed blocks have total size v, induction
gives at most 2^(v−|U|) continuations after choosing U. Sum these
bounds and start with one continuation at the empty list. Equivalently
a prefix code can charge each choice at most its own size. Terminal
blocks are placed last in public order.

Including the set of trigger ranks still costs at most 7m bits
altogether. For a public menu one may discard descriptions failing
the count bound. Thus the [deterministic price search](../prices/PRICE_CHAIN.md)
with parameter b uses O(bm) comparisons and yields a crossing cover
of size at most 21m/b. As in [the candidate search](../general/SEAL.md#4-choose-a-partition-we-can-actually-use),
choose a feasible plan of minimum cover size. Require the ordered
crossings, trigger size lower bound and tests on the resulting
components stated above. Only the hidden witness needs to come
from the actual order.

## Descend one level

At depth allowance j+1 the call is on a connected matroid outside
level j+1. Choose the minor L and partition witnessing failure
of the defining condition. Apply the [local cut predictor](LOCAL_CUT.md)
to this partition. This specifies one ordinary minor per block,
possibly in the reversed dual, on disjoint grounds of total size m−q.
It needs only rank-sized predictions. The cost in missed winners is
at most K plus the sum of the local misses. Its choice of polarity
and any padding require no comparisons.

None of these minors contains a packing at level j, by the witness
and dual invariance. Run the preceding ordered split on each.
Predict each trigger loses. Recurse with allowance j on the resulting
components, which are outside level j. Disconnected inputs can always
be separated first. At allowance 0 use the terminal solver or sort at
most 2047 labels. The local cut step can produce dependent predictions,
which are permitted here. The [improving cut bound](../exchanges/IMPROVING_CUTS.md)
for the ordered split needs only rank-sized child predictions too.

To return from L, pad the prediction arbitrarily to the original
rank. This loses at most q additional winners. Deleting d labels
keeps all other original winners. Contracting c labels leaves a
subset of the winners just before contraction, by diminishing
returns on the free labels. Its size drops by at most c, counting
contracted winners too. Thus at most d+c original winners are
absent from the true optimum of L.

In total, in addition to the children's misses, the level costs at most

    m/(2048·2^j) + 21m/b + m/sⱼ

missed winners. The three terms are respectively the removals and cut, the cover
and the triggers. In particular one need not name the problematic
labels in the local cut.

## Accounting and consequence

Use b = 32768 (1+h). At a given allowance the sum of sizes is at
most n. The first and last terms each sum to at most 2n/2048 over
all levels. The middle term sums to at most 21n/32768. Together
these are below n/96. As the total work is O(n (1+h)²) comparisons,
[prediction and repair](../repair/PREDICT.md) gives the claimed exact bound,
using the same depth ceiling throughout.

Thus any minor-closed class with no expected linear comparison bound
must contain connected obstructions at every level, even when the
base excludes a chosen deterministically easy family. The converse
is not asserted. For example, the definition tests simultaneous
minor packings without asking whether their internal problems can
be optimised by an entirely different method.

### A separate quantitative transfer

In [the excluded direct sum theorem](../general/SEAL.md#6-excluding-a-direct-sum),
let s be the largest size among the t nonempty forbidden summands,
and C the maximum expected comparison rate of the individual solvers.
One gets the explicit rate

    O(1 + C + (log₂ t)/s).

Every closed block contains each summand as a minor, hence has size
at least s. There are at most m/s choices to encode in succession,
each from fewer than t available minima. The resulting log menu size
is O(m(1 + (log₂ t)/s)). Scale the price parameter proportionately
for the same constant error fraction. The original proof solves
triggered blocks exactly, so no lower bound on s is necessary.
This applies for t ≥ 2, with t = 1 immediate. In particular even
exponentially many copies in the size of the forbidden minor can
have constant extra cost over the single-exclusion rate.

## Scope of verification

[PackingDepth.lean](../../LinearMatroid/PackingDepth.lean) proves the
order count under the scaled inequality for available choices,
the summand growth bound and the final error arithmetic. In the
order lemma take the choice function to be empty on invalid lists.
The packing-to-choice implication, recursive construction and its
cost are written proofs using the partially formalised
[seal](../general/SEAL.md#what-has-been-checked) and [local cut](LOCAL_CUT.md)
arguments.
