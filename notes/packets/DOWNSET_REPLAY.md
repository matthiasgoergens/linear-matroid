# One-sided cutoff rules suffice

[Sampling whole keys](KEY_DONORS.md) reduces the error term for one-sided overlapping cutoffs to O(e H^(1+η)) by protecting donors across repeated labels.

[Paired delays](PAIRED_DELAY.md) pay for unresolved keys by disagreement on one shared sample and improve the exponent for imperfect one-sided cutoffs.

A single family of overlapping blocks can explain why labels lose.
No reverse family is needed. The central step is to recurse on
**fewer prices on the original matroid**. Merely deleting unsampled
labels could invalidate the explanation after prior comparisons.

## Result

Take a matroid on n labels and any known comparison order P.
Minimise in a strict order extending P. Fix g public blocks, each
label in at most d of them, for fixed d ≥ 1. In each extension of P
choose one cheap prefix in each block. Predict a win for x if it
passes **all** incident cutoffs, vacuously if it has none.
Let e be the worst over extensions of the minimum Hamming error.
Different extensions can use different cutoffs and exceptions.

For H = 1 + log* n and any fixed η > 0, exact optimisation takes
the following expected additional weight comparisons on each input:

    O_{d,η}(n + (g+e) H^(3+η)).

For e = 0 the bound improves to

    O_{d,η}(n + g H^(2+η)).

Unweighted searches are free. In particular the error parameter
can be determined by enumeration. A presentation by g upper quotas
has e = 0 since a failed insertion witnesses a full block with no
later winner. More generally only the cutoffs on legal orders are
required. A linear comparison preparation giving expected g+e at
most O(n/H^(3+η)) on arbitrary matroids would prove the general
conjecture. We have no universal construction of those blocks.

[Two-sided replay](BLOCK_REPLAY.md) has a better rate when both
families are available. Here we replace its reverse pass by a
sampling step which applies to arbitrary matroids.

## 1. Compress the keys

A node has the original labels, divided into m variable keys
and an optional public last bucket. A key is a bundle of labels
in fixed internal order. The node asks for ordinary greedy on
the original matroid with the bundles in price order, followed
by the last bucket. We maintain a partial order R on the keys.
Every linear extension of R expands to an extension of P.
Start with singleton keys and R = P. Add all comparisons learned
within the node to R before sampling. A fixed last bucket needs
no price comparisons.

For any subset S of keys, **delay** each key i to the price of
its cheapest weak R-successor in S, or to the last bucket if
there is none. This gives a node on |S| keys. Keep old bundles
intact. Break ties between them by a public extension of R,
putting the old last bucket last. Each selected key keeps its
price, and is last among those assigned to it. A key can only
move to a weakly later price. Delay times are monotone on R
because successor sets shrink. Impose on S each comparison
between distinct finite suppliers forced by this monotonicity.
This ensures **every** legal child order expands to a legal
parent order. The actual order satisfies all these constraints.
The suppliers are found by one [batch of minima](../batches/BATCH_BASES.md)
in expected O(m) comparisons. Freeze the node's R for both child
constructions so the first child's internal queries do not change
the sampling experiment.

## 2. A recursive step with a one-sided proposal

Suppose an independent set C of size rank(M)−k is available and
misses in the following sense: in *each* legal parent order at
most h members of C lose. We will obtain such proposals below.
They need only be nearly correct in this one direction.

Write N = M/C, of rank k. On any legal order with original answer
G, the answer F in N is contained in G−C by diminishing returns.
Consequently

    |(G−C) − F| = |C − G| ≤ h,    |G △ (C ∪ F)| ≤ 2h.

The first equality counts labels lost by contraction. In particular
a recursive solution in M gives an exact solution in N on the
same order by [count repair](../repair/ROOT_REPAIR.md), forecasting
from G−C. The sum of absolute errors in counts per key is at most
the membership error. The known last bucket can be processed
directly after the variable keys, or treated as an extra public
key. With J = H ceil(log₂(2H))² the expected repair cost is
O(m + Jh) for m ≥ 1, including when h > m by the square-root bound.

Sample keys independently at a fixed rate ρ. Recursively solve
the delayed node on S in M and recover its answer in N as above.
For key x let Xₓ be the union of original bundles at weak
R-predecessors of x. In N define

    Aₓ = union of Xᵧ over sampled keys y cheaper than x,
    jₓ = r_N(Aₓ ∪ Xₓ) − r_N(Aₓ).

Keep the keys U with jₓ > 0. This uses a batched filter below.
The variable part of the delayed order through any sampled key
is exactly the union of the downsets through that key. Hence
the jₓ on sampled keys telescope to at most k. Each jₓ ignores
its own coin, so

    E |U| ≤ E Σₓ jₓ ≤ k/ρ.

Every original-order winner of N in a variable bundle forces
its key x into U. Indeed Aₓ lies entirely before the bundle
and Xₓ includes the winning label. Delay the parent keys again,
now to U. Those winners retain their prices and can only lose
predecessors. Winners in the old last bucket keep the same
predecessor sets. Thus all winners persist, and equality of
basis sizes proves that the N answer is unchanged.

Recursively solve this second delayed node in M. If its answer
is G', then G' and the desired G are each within 2h bits of the
**same** C ∪ F. Repair G' under the original node keys at expected
cost O(m + Jh) and return the exact result. In particular at h = 0
we can simply return G'. The recursive calls themselves always
use M, so neither contraction nor restriction needs to preserve
the cutoff hypothesis.

### Computing the filter without sorting S

Let B be the recovered N basis on the delayed sample. Drop its
last-bucket members for this calculation. For sampled x the gain
is the number of its bundle's wins, counting all bundles assigned
to it. For each unsampled x and T ⊆ S let B_T denote the members
assigned to T. Use

    fₓ(T) = r_N(Xₓ ∪ (B − B_T)) − |B − B_T|,

a monotone submodular function by [occurrence filtering](../batches/OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma).
At T equal to the sampled keys dearer than x the value is jₓ:
the retained part of B spans the corresponding union of downsets.
Apply [batched spanning](../batches/SPAN_BATCH.md) after subtracting
the value at ∅. It recovers all these values for expected
O(m log₂(2+k/(ρm))) comparisons by concavity. No separate queries
for the potentially many members of Xₓ are needed.

## 3. Propose on repeated keys

Fix a small constant ε > 0. Use an ambient size N₀ ≥ n, and put
b = N₀/m. We need E k ≤ εm, even though there can still be n
labels. We operate on **labels** in the original order P. The
true order used by the pass is the current expansion. We can
compare two labels by at most one key comparison. More importantly
we can batch many requests on only m keys.

In each block of size s form consecutive chunks of length
ceil(K⁻¹s), shortening the last, with K = ceil(8db/ε).
The sum of maximum chunk lengths is at most εm/8 + g.
Use [batched selection](../batches/BATCH_SELECTION.md) for the
prefixes defining all chunk boundaries. Total requested volume
is O_d(nK), so the cost is O_{d,ε}(m log₂(2+b)). Chunk maxima
are another batch on the same keys. Ties within keys are public.

Give each chunk after the first a marker just after the preceding
maximum, using even positions in the expanded order and odd gaps.
Optionally sample individual labels at rate 1/D, giving them
their exact positions as extra markers. Propagate maximum markers
along P with default zero. The proxy order by these timestamps
and fixed topological IDs extends P. It need not keep bundles
intact. Compute its basis W. As in [shared donors](BLOCK_REPLAY.md),
each W member requests a later W member in every incident block.
A donor in a later chunk has timestamp strictly above the true
position of the requester.

**Exact cutoffs.** Omit the random sample. Use every W member
with a later W member in every incident block as a proposal.
Each block can exclude only its last occupied chunk. For each
proposed x splice the true prefix through x in front of the
remaining proxy order. This extends P and all its donors still
win since the entire prefix already preceded them. Hence x wins
by the cutoff hypothesis. This proof applies to every expanded
parent order consistent with the pass comparisons. Thus h = 0
and k ≤ εm/8 + g.

**Imperfect cutoffs.** Use the sample, and set c = ceil(8dbD/ε).
A small change to the grouping in shared donors avoids paying c
per chunk. In each block list W members in chunk order, with
arbitrary order inside chunks. Write l for its largest chunk size.
Group the list into consecutive groups of c starting at the first
position. Give request at position i the group starting at the
first group boundary at or after i+l, provided it is full.
All donors are in strictly later chunks. A group receives at
most c requests. At most l+2c requests per block go unserved.
Select one uniform representative per used group after seeing W.

For each target still proposed, compare its position against
the minimum timestamp of any selected donor weakly above it in
P. Drop the target if strictly above this minimum. As in
[the interference calculation](BLOCK_REPLAY.md#why-adaptive-choice-of-candidates-is-harmless),
the expected number of these drops is at most dnD/c ≤ εm/8.
This uses sampling of labels even when many share a key.
The simultaneous splice in that proof gives h = dc e on every
extension consistent with the comparisons. Thus

    E k ≤ εm/4 + (1+2c)g.

All proposals form an independent set since they are in W.

**Implementing the pass.** A fixed marker is a key together with
a public offset within the bundle, or a public last-bucket position.
Any batch of O_d(n) extrema is reduced by collapsing each query
to one occurrence per key and resolving the winning key's offset
for free. The cost is O_d(m log₂(2+b)). The individual drop
tests could number n. Remove tests fixed by internal offsets,
then use [sparse comparison reporting](../batches/CELL_SPAN.md)
on the key pairs. At most the number of drops are true distinct
comparisons, so this costs expected O(m). Exact answer recovery
from timestamp counts uses the [grouped solver](../repair/HYBRID_PASSES.md)
as in shared donors. With v distinct markers including bottom,
its conditional cost is

    O(v H log₂(2H+n/v) log₂(2+n/v)).

There are at most O_{d,ε}(1+bg) chunk markers and an expected
n/D additional markers in the imperfect case. All the resulting
outputs, including the identities of proposed labels, hold on
every key order respecting the recorded comparisons. Use exact
comparison trees, fixing random bits outside the null events
for the finitely many input orders.

## 4. Paying for the recursion

Choose 0 < σ < 1/10 sufficiently small depending on η. Put

    B = H^(1+2σ),     Φ(m) = m (N₀/m)^(1−σ) = N₀ / b^σ,

with Φ(0) = 0. The node with m = 0 is free. Choose fixed ρ
and then ε so small that ρ^σ + (ε/ρ)^σ ≤ 1/2. Whenever
E k ≤ εm, concavity and the two child sizes give

    E [Φ(|S|) + Φ(|U|)] ≤ Φ(m)/2.

It remains to pay O(Φ(m)) locally. Bounded H is handled directly
by the general solver, with a constant depending on η. For b ≥ B
stop recursion and use the grouped solver on m keys, processing
the known last bucket separately. This costs O(Φ(m)) since

    H log₂²(2H+b) = O_σ(b^(1−σ))     for b ≥ B.

Indeed (1+2σ)(1−σ) > 1. For b < B take D = ceil(J b^σ)
when sampling. The grouped solver cost for v markers is at most
O_σ(J v + Φ(m)): for n/v ≤ (2H)^4 both logarithms are O(a),
where a = ceil(log₂(2H)), and otherwise the cost is
O(n/H²) by the growth of the logarithm. Thus the random markers
cost O(Φ(m)) in expectation. Also J = O(Φ(m)) since
b < B and N₀ ≥ n. All m log₂(2+b) terms fit.

In the exact case use N₀ = n + g H^(2+η). The required inequalities
g ≤ εm/2 and J b g ≤ O(Φ(m)) follow for large H from

    J B^(1+σ) = o(H^(2+η)).

In the imperfect case use N₀ = n + (g+e) H^(3+η).
Here c = O_{d,ε}(J b^(1+σ)). The inequalities
(1+2c)g ≤ εm/2, J b g ≤ O(Φ(m)) and J h ≤ O(Φ(m))
follow for large H from

    J B^(2+σ) + J² B^(1+2σ) = o(H^(3+η)).

Both exponent requirements hold by taking, for instance,
σ = min(1/20,η/20). These real scales are for analysis.
One may work with dyadic roundings and rational exponents
strictly within the slack. The ambient size is just a billing
parameter. No new elements are required.

The expected total potential at depth i is at most 2^(−i) times
the initial one, which is at most N₀. Positive-size nodes have
potential at least one, so the recursion terminates almost surely
even if a sample sometimes retains all keys. Equivalently, count
every child on the hypothetical tree defined with exact mathematical
answers. The finitely branching tree is almost surely finite,
and induction up that tree proves correctness. This gives the
claimed bounds.

## What remains open

The recursion uses only a single approximate subset of winners
at each node. More generally it works for any original-transcript
property giving the following procedure on *regroupings* of its
labels. With m variable keys and b = n/m below B, in expected
O(Φ(m)) comparisons leave expected residual rank at most εm
and certify at most O(Φ(m)/J) mistakes in the proposed independent
set on every still possible key order. This asks for stronger
accuracy as the number of keys decreases. A mask that merely
predicts well on the actual order need not work on either delayed
order. We do not know how to obtain the required guarantees on
all matroids.

## Checks

[DownsetReplay.lean](../../LinearMatroid/DownsetReplay.lean)
proves monotonicity, the prefix identity, survival of every
winning key and persistence of its winning occurrences after
delay. [BlockReplay.lean](../../LinearMatroid/BlockReplay.lean)
covers the shared witness implications. The whole recursion,
probability and comparison bounds are written proofs.

[Small checks](../../scripts/check_downset_replay.py) enumerate
7,620 samples on 210 binary instances with repeated keys, partial
orders, a last bucket and possibly wrong proposals. They check
the exact sampling identity, both expansions, prefix ranks and
the error bounds. They use direct greedy and rank evaluation,
not the fast comparison subroutines.
