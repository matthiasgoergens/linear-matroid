# Even the union can force sorting

[Three-row tables](TRIPLE_TABLE.md) give an instance-sensitive bound
using the splits where three-row witnesses can add new winners.

[Four released rows](PROJECTION_HOLES.md) suffice to encode arbitrary
pair thresholds, even on two bases with an easy ordinary optimum.

[Batch repair](BATCH_REPAIR.md) uses the union U of greedy answers on
T after contracting B − J, for all J ⊆ B of size at most t. The
[graphic table example](PROJECTION_WIDTH.md) shows that asking which
projection chose which label can cost a full sort.

**Theorem.** Computing U alone can require Ω(n log n) comparisons,
even for a nested matroid supplied as two disjoint bases. This holds
in worst-case expectation for Las Vegas algorithms, even allowing up
to n/32 wrong membership bits on every run. All weights are distinct.
The same lower bound holds for deciding just whether all designated
probes belong to U, with an exact yes/no answer.

The construction uses t proportional to n. Direct sums give an
Ω(n log t) obstruction for growing odd t on laminar matroids. For t = 2 the
[row refinement reduction](ROW_SPLIT.md) and [batched anchor
search](TABLE_ROUTE.md) now give an expected linear algorithm.

## What this rules out

U is the **unique smallest** set of outsiders preserving all the
clipped gains in the batch proof. In its notation we ask for D ⊆ T with

    g(X ∩ D,Y) ≥ min(t,g(X,Y))

for every cheap prefix X of T and every Y ⊆ B. The clipping lemma
shows U works. Conversely, for |Y| ≤ t the right side equals g(X,Y).
If a projected winner were omitted, at its arrival the retained prefix
would have rank at most the preceding prefix rank, strictly too small.

Thus even computing a feasible D with ≤ n/32 extra elements can force
sorting. Our application only needs the particular Y determined by
the same weight threshold as X. It can also tolerate extra labels if
it can process them cheaply. These are two ways to evade the obstruction.
There is no lower bound here for finding a single optimal basis.

## Constructing a rank test for each probe

Use m ≥ 2, n = 8m, t = 2m+1. The outside basis T consists of 2m
anchors, m probes p₀,…,pₘ₋₁ and m data labels. The supplied basis B
has m ordered pairs of special labels and 2m filler labels.

Impose a total quota 4m. For 0 ≤ j ≤ m let Lⱼ contain all anchors,
the first j probes and the first j special pairs. Give Lⱼ quota 2m+j.
These are nested constraints. Both T and B meet every quota and have
size 4m. Put anchors first, then interleave probes in index order
with data in any order, then put B last. All other orders are fixed.

**Probe rule.** If k data labels precede pᵢ then

    pᵢ ∈ U   iff   k ≤ i.

For a nested quota matroid the rank of a set is its size less the
maximum positive overflow over any quota, taking zero if none overflows.
Indeed at least that many deletions are necessary. Deleting that many
elements in order of smallest containing quota set suffices, because
it deletes as many as possible from every chain member simultaneously.

We may contract exactly 2m−1 labels C from B. A winner persists on
contracting fewer, by diminishing returns. Let c(j) count contracted
special labels from the first j pairs. Compute rank on C plus the
outside prefix, immediately before and after the probe. Use a = 0
before and a = 1 after. The respective overflows are

    whole ground     i + k + a − 1
    Lⱼ               c(j) + min(j,i+a) − j.

The probe wins precisely if the maximum, including zero, stays unchanged.

* If k > i, the new whole-ground overflow exceeds 2i. Every unchanged
  chain term (j ≤ i) is at most 2j ≤ 2i. Every other term increases
  by one. The maximum strictly increases for every choice of C.
* If k ≤ i, retain under contraction both special labels from each of
  the first i pairs and fill the remaining 2m−1−2i places with fillers.
  Then c(j) = 2 min(j,i). Before the probe Lᵢ attains 2i. After the
  probe all terms are at most 2i. This proves the rule.

## Why a single bit costs a sort

Use the m! interleavings

    p₀, x₀, p₁, x₁, …, pₘ₋₁, xₘ₋₁

where the x's run through permutations of the data labels. All probes
win. Suppose two such inputs reach the same deterministic leaf. Let
f(x) and g(x) denote the slots occupied by data label x. Move each
data label to slot min(f(x),g(x)), breaking ties arbitrarily within
slots. Empty slots are allowed. This is a legal input.

Every comparison on the path still holds. In fact assign pᵢ key 2i
and its slot key 2i+1. Taking coordinatewise minima preserves every
common strict inequality. Tie-breaking therefore affects no queried pair.

Before probe i the mixed order contains the **union** of the two
size-i data prefixes. If the prefixes differ, more than i data
labels precede the probe and it loses. Distinct permutations differ
at some such boundary. Thus even the all-probes decision requires
distinct leaves for all m! inputs. The promise that the probes are
ordered is preserved. Alternation is only a hard distribution, never
a promise to the algorithm.

## Allowing errors

If a leaf predicts U with at most e membership errors on every input,
the two permutations at that leaf can differ at at most 2e prefix
boundaries. Otherwise the first and mixed orders differ on more than
2e probe bits yet receive the same prediction.

Fix one permutation at the leaf. For any other one, cut at every
matching prefix boundary, including both ends. Each block has the
same set of data labels in both permutations. If d boundaries differ,
blocks of lengths b contribute ∑(b−1) = d. Given the cut locations,
there are at most ∏ b! ≤ m^d permutations, by leaving the last position
of each block forced. So each leaf covers at most 2^m m^(2e) inputs.
For e ≤ n/32 = m/4, uniform average depth is at least

    log₂(m!) − m − 2e log₂ m = Ω(m log m).

This follows from the prefix code inequality for leaf probabilities.
Fix the random bits and then average to obtain the same bound for
worst-case expected comparisons. The argument requires the error cap
on every run and gives no such conclusion for an expected error cap.

For b disjoint copies with the **same** t, the union restricts to the
local union on each copy. Any local J is available globally, and
contractions in other components do not affect it. Fix copy order and
mix independently within copies. With N = 8bm labels the same counting
bound becomes b log₂(m!) − bm − 2e log₂ m for e ≤ N/32, giving the
claimed Ω(N log t) family. In particular taking t slowly growing does
not make computing these unions linear in general.

## Verification scope

[UnionBarrier.lean](../../LinearMatroid/UnionBarrier.lean) proves both
directions of the probe rule from the overflow expressions, feasibility
of the packed counts, preservation of comparisons under minima, and the
mixed-order collision. The rank interpretation, decision-tree counting
and direct sums are written arguments. [scripts/check_union_barrier.py](../../scripts/check_union_barrier.py)
runs greedy using only quota independence on 16,184 projected instances
through m = 3, then checks 14,400 pairs of permutations at m = 5.
