# One batched filter for all scales, and what can go wrong

[Fresh training](FRESH_BLOCKS.md) avoids the obstruction below by keeping all released rows and sampling blocks again after thinning.

The [shared anchor](SHARED_ANCHOR.md) leaves the problem of finding
external winners for a hierarchy of blocks. Here is an exact algorithm
that needs only **one batched filtering step per polarity**. The bill
depends on the sensitivity of those winners to independently removing
competitors. Even vanishing original cut ranges at all but the bottom
level do not control this sensitivity.

## The statistic

Fix the two training answers and work first in one polarity. Contract
F(S). The remaining rows D = B − S form a basis. Call all other
remaining labels Y, including the old training rows that lost.
For block U contract D − U and offer the free rows against a subset
T of Y. Denote the free optimum by G(U,T). The needed external winners
are G(U,Y) − U. Write

    hⱼ(T) = Σ at level j |G(U,T) − U|.

Take nested partitions from fine to coarse, with block sizes at most
16^(t+j). Give each y in Y an independent random priority and take
nested decreasing samples Tⱼ with marginal inclusion qⱼ = 2^(−j).
Equivalently start with Y and flip fresh fair retention coins at
each step. Define

    V = Σⱼ E hⱼ(Tⱼ) / qⱼ.

For m labels the algorithm finds covering lists of expected total
length exactly V with expected comparison cost

    O((1+t)² (m + V)).                                      (1)

The other polarity has its own V*. No bounds are supplied. In
particular the list hypothesis of the shared anchor theorem follows
if E(V+V*) = O(m) over the marks on each reference release there,
since m(1+t)² = O(√(nm)).

## Compute the pilots bottom up

At level zero compute G(U,Y) for every block. At each subsequent
level j the free rows that won in their child still win. Their
forced predecessors only shrink on releasing more rows, and we
remove challengers. Contract those winners. Let dⱼ be the sum of
row losses at level j. We have

    dⱼ ≤ |Tⱼ| + hⱼ(Tⱼ).

Every row loss is paired in count with a winning challenger. Inside
its own block a challenger is counted at most once. At level j+1
the remaining ranks sum to exactly dⱼ. The entire set of distinct
keys in this batch has size at most dⱼ + |Tⱼ₊₁|. Thus by
[rank dispatch](../batches/LOCAL_CORE_BILL.md) it costs expected

    O(|Tⱼ₊₁| + (1+t+j)² dⱼ)

to get the next answers. Use fresh solver randomness. The first
level costs O((1+t)² m) by total rank at most m. Sum using
E|Tⱼ| ≤ m qⱼ and bounded (1+j)² qⱼ.

## Restore external competitors individually

For every U at every level report each y in Y − U that wins when
added individually to Tⱼ. This is one [group report](../batches/GROUP_REPORT.md)
over all levels. For each missing candidate use its fundamental
support in the pilot optimum, in the minor with only D − U
contracted. The pilot contractions were just a way to calculate
this optimum. Include the already sampled external winners directly.

Every desired winner is reported. Each report ignores the candidate's
own coin at that level, and the reports hitting Tⱼ are precisely
the sampled external winners. Thus the expected output length is
V, including repeated labels in different blocks. The filter costs
expected O(m + V). It is essential here that we finish all pilots
before doing any restoration.

**Refinement for reconstructing the final answer.** At level j
the true hⱼ(Y) is bounded by the number of reports. To absorb the
polynomial reconstruction cost in (1) one would need more decay.
Indeed the estimate hⱼ(Y) ≤ E hⱼ(Tⱼ)/qⱼ alone pays no such factor.
A sufficient condition for linear reconstruction given the two
training answers and t = 0, without any range assumption, is

    Σⱼ (1+j)² (hⱼ(Y) + hⱼ*(Y*)) = O(m)

in addition to V+V* = O(m). The shared anchor range hypothesis
already gives this in expectation.

## A binary obstruction at many scales

Let k = 16^a, N = k². Form N independent pairs of coordinates bᵢ,rᵢ
and include these rows and zᵢ = bᵢ + rᵢ. For each residue c modulo
k include k copies of

    x_c = Σ_{i ≡ c mod k} bᵢ.

Use binary arithmetic. There are 4N labels. Prices order the groups
z, b, x, r from cheap to dear, breaking ties publicly within groups.
Pack each triple bᵢ,rᵢ,zᵢ in a four-position cell with one empty
position. Follow all cells by the copies. Partition consecutive
positions in aligned groups of 16^j, padding the end if necessary.

At every j ≥ 1 all block-union ranges vanish. The triples are intact.
In a cross-only query z has no free rows in its support, and each
x is blocked by cheaper or forced b rows. In fact no x can ever win
under any reference release, because all b rows are forced or
already scanned when x arrives. Thus all true primal external
additions vanish on intact blocks, for any S. This example is
easy for the original [cut-load algorithm](../cuts/CUT_LOAD.md).

Now draw S exactly as in the shared anchor theorem starting at
singletons with fixed δ. For each i the event bᵢ ∈ S, rᵢ ∉ S
has probability at least δ(1−2δ). It suffices to mark the singleton
bᵢ and avoid every mark containing rᵢ. In that case zᵢ wins training,
rᵢ is still a row and bᵢ becomes a challenger. Modulo zᵢ it equals
rᵢ. Modulo training and all forced rows outside an intact triple
block U, each b outside U vanishes because the training winners
and remaining rows span their own triples.

Consider 1 ≤ j ≤ a. In U the indices have distinct residues.
Consequently for each such i in U the copies of x_{i mod k}
project to rᵢ alone. No other residue can compete there. If the
pilot drops bᵢ, the **first copy** is light regardless of its own
coin. It is outside U. This gives at least

    N δ(1−2δ) (1−qⱼ)

expected reports per level. Even the pilot itself takes an external
winner there with conditional probability 1−(1−qⱼ)^k given the
dropped bᵢ and the specified marks. This is bounded below by a
positive constant since k qⱼ ≥ 1. Hence the expected sum of pilot
external counts is Ω(N log N), and V is larger still.

This refutes the proposed output budget for this sampling rule.
It is **not** a comparison lower bound. Different blocks can report
the very same key. A way forward would be to retain the cheap
competitors that suppress those reports, or to share repeated
answers without paying for all their occurrences.

[Lean](../../LinearMatroid/AnchorFilter.lean) proves persistence of retained
winners under simultaneous release and thinning, individual coverage
and the coin identity. [Small scans](../../scripts/check_anchor_filter.py) check
pilot contractions, restoration, the weighted identity and the
binary example. The complexity and asymptotic construction are
written proofs.

[Retaining local competitors](LOCAL_GUARD.md) gives a pointwise
smaller family of reports at the same comparison rate. It removes
the primal obstruction here, though one extra distant row can
defeat the locality test.
