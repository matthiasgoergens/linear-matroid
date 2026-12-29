# A sampled winner can use earlier places on a hidden list

[Counting capacity increases](PILOT_BREADTH.md) gives expected linear comparisons for the union of k copies of any matroid when k ≥ L^(1+η) for any fixed η > 0, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

Suppose one winner can use the first place, another can use either
of the first two, and so on. The list describing these permissions
can be completely unrelated to weight order. Retain each winner with
probability 1/q and give each survivor q requests. A shortage anywhere
on a list of length m costs at most **√((q−1)m)** in expectation.
This lets us use asymmetric permissions in place of interchangeable
groups. The lists themselves can be hidden.

Here is a comparison bound for arbitrary matroids with a supplied
integer submodular function. The function can be derived from
overlapping sets, or chosen after preliminary comparisons. The
bound depends on the actual order. Unweighted search is free.

## Certificate and bound

Take a normalised monotone integer submodular f on n labels. For
the moment optimise the matroid with independent sets I satisfying

    |I ∩ A| ≤ f(A)    for every A.

Let G be its greedy answer, cheap first, with a strict tie break.
Write H = 1 + log* n, L = ceil(H log₂²(2H)), P = L ceil(log₂(2L)).

For analysis choose a chain starting at the empty set of sets T
tight at G, meaning f(T) = |G ∩ T|. Make each difference a layer.
The remaining tail is a final layer consisting entirely of winners.
Require that whenever a loser precedes a winner in weight order,
the loser belongs to a strictly earlier layer. Such a chain always
exists. Each layer i has previous cumulative set T and winners W.
Partition W into ordered lists C such that for every A ⊆ W,

    f(T ∪ A) − f(T) ≥ Σ_C last_C(A),                         (1)

where last is the largest one-based position touched, zero if none.
Singletons always work by feasibility and tightness. In a larger list
a request at position j has access to the first j places. Different
lists must fit **together**. The test includes the tail.

**Theorem.** Given f alone, exact optimisation costs expected

    O(n + P √L Σ_C √|C|) ≤ O(n + P √(L h |G|))

weight comparisons for h lists overall. One algorithm enjoys the
best bound over all such certificates. In particular h ≤ n/(L P²)
suffices for linear comparisons. No condition is imposed on minors.
The algorithm does not learn the lists, the chain or G in advance.

## Application to arbitrary overlapping sets

Fix an ordinary matroid M and a public family of sets. Write D(x)
for the intersection of all sets containing x, using the whole
ground for an empty intersection. Use

    f(A) = rank_M(⋃_{x in A} D(x)).

This is submodular by rank submodularity and monotonicity. It
dominates rank since x belongs to D(x). Suppose every actual loser
belongs to a [tight witness](../ideals/UNORDERED_PRICES.md) in the family,
a set filled to rank by actual winners all cheaper than this loser.
This holds for a matroid presented by upper quotas on the family,
since adding a rejected element violated a quota on arrival.

The f answer is then exact for M. The true winners are feasible.
Each witness U has f(U) = rank_M(U), so it rejects its covered
loser in the f scan too. Take successive unions of chosen witnesses
as their losers arrive. These sets stay tight by submodularity and
are closed under D. They contain every loser by its arrival and
admit no winner before its arrival. Thus they give a valid chain.
One may also take the whole ground as a final tight set.

Within each layer partition the winners into lists so that for
j ≤ k the jth label belongs to D of the kth. Equivalently the sets
containing a winner can only disappear as we move down a list.
Then the union defining f(T ∪ A) contains the earlier winners and
every indicated list prefix, all independent together in M.
This proves (1). In particular one can pay the sum of the widths
of the inclusion orders of winner signatures **inside the layers**,
breaking equality by ID. The family may contain many sets that are
never used as witnesses. They still affect these signatures.

One can also take D(x) to be the known weak predecessors of x in
any comparison transcript. True prefixes are closed under D, so
greedy agrees on every prefix. Take prefixes through successive
losers as the tight sets. Any chain cover of the winners between
losers works, and other tight chains may do better.

Always verify the resulting answer in M by [set maxima](../../THEORY.md#verification-and-sampling)
and fall back to the general solver if needed when using a promise
about the actual order. For a general sufficient condition, it would
suffice to construct f cheaply with the correct answer and small
list charge on every input. Taking f equal to ordinary rank alone
forces singleton lists by (1) on singletons, so this is open.

## Why a globally exact presentation can be too restrictive

Suppose the unit constraints of f give exactly the independent
sets of M. Every circuit C forces f(C) = |C|−1. Indeed the
dependent set C must violate some inequality on A. If C ∩ A
were proper, that intersection would be independent and hence
satisfy the same inequality. So C ⊆ A, and monotonicity gives
the upper bound. Deleting one member of C gives the lower bound.

Consequently a label belonging to a circuit of size at most c
can occur only in positions 1 through c−1 of a list, even after
contracting earlier layers, since its marginal is at most f({x}).
If every label belongs to a triangle and the rank is linear, this
method's list charge is large for **every** globally exact f.
For instance take disjoint triangles. That problem is itself easy.
The obstruction is to this certificate, and suggests using f that
only needs to agree on the given transcript or the actual order.

## Why sampling works

Use q copies per sampled label with public internal tie order. On
occurrences impose capacity f(A) on the copies with labels in A.
For any occurrence set X, with X(A) its count on A, its rank is

    R(X) = min_A f(A) + |X| − X(A).                           (2)

Indeed this quantity vanishes at empty, is monotone with increments
zero or one, and is submodular by taking intersection and union
of minimisers. Each occurrence contributes one if present and its
label is outside A, a jointly submodular term. This proves the
matroid assertion including the q = 1 case. At q = 1 the greatest
minimisers inside successive weight prefixes form a nested tight
chain by the [union argument](UNION_PILOT.md). Equality in (2)
forces every earlier loser inside the minimiser. No later winner
is present. This proves chain existence.

Fix the certificate before sampling. Delay winners until we read
each layer's winners and then its losers, in layer order. Winners
can permute among themselves, as can losers. No winner passes a
previously earlier loser to the left. Thus on any sample the total
number of winning copies of G can only decrease, by diminishing
returns for an adjacent swap. This rearrangement is only for analysis.

Let X be the sampled copies of W in one layer. The number accepted
from X in the delayed scan is at least R(all copies of T plus X)
minus R(all copies of T), by contracting even the unsampled copies
of T. The second rank is f(T) by tightness. In (2) for the first
rank we can insist that A contains T. Adding T increases f by at
most f(T)−f(A ∩ T) ≤ |T − A| by feasibility of G and tightness
of T, and saves q|T − A| outside copies. Drop all other labels
outside T ∪ W. Thus at most

    max_{A ⊆ W} ( X(A) − (f(T ∪ A) − f(T)) )

copies are lost in this layer. By (1) this is at most the sum
of the peak prefix excesses on its lists. On a list with demands
a_j in {0,q}, put

    Z = max_{0 ≤ j ≤ m} (a₁ + ... + aⱼ − j).

Indeed the prefix ending at last_C(A) contains all its demand in A.

Let Z₀ sum these peaks through the last tight set and Z₁ on the
tail. Let c be the count of G in the last tight set, and D the
sampled demand from those c winners. Total missed copies are at
most Z₀+Z₁. Total accepted loser copies are at most c−D+Z₀,
since all losers occur inside the tight set in the delayed scan.
Both inequalities transfer to the true order by the swap argument
and invariance of total rank. Since E D = c, the expected absolute
count error e_q relative to q times sampled G satisfies

    e_q ≤ 2 Σ_C E Z_C ≤ 2 √(q−1) Σ_C √|C|.                  (3)

To see the last step expose a list from right to left. Prepending
a demand a replaces the peak x by max(0,x+a−1). Conditional on
the tail, its squared expectation is at most x²+q−1 because a
has mean one and variance q−1. Iterate and use Cauchy–Schwarz.

## Recover the exact answer

Use the [nested sampling and count repair](BLOCK_PILOT.md#3-exact-comparison-budget)
with singleton blocks and ranks (2). For clarity take independent
fair thinnings to q = 2,4,...,Q with L ≤ Q < 2L. Solve the sparsest
level with the bounded multiplicity solver at expected cost O(n).

At each ascent, on each parent label compute the child count with
that label forced present. Given the child answer the augmented
count on an absent label x is the rank gain of its q copies over
the strictly cheaper child winners. The occurrence filter uses one
submodular spanning query per missing label with value at most q.
The expected bill is O((n/q) log₂(2+q)) by the same batch argument
as for singleton blocks. These costs sum to O(n).

The forced count ignores the label's own thinning coin. Hence its
expected total error on the parent relative to q times G is 2e_q.
Halve the counts and round to nearest. The expected prediction
error against the actual parent is at most 2e_q + e_{q/2}.
[Count repair](../general/KEY_SEAL.md) makes that answer exact. The per-key
terms sum to O(n) and (3) sums geometrically to the theorem.

## Checks

[LayerDemand.lean](../../LinearMatroid/LayerDemand.lean) verifies prefix
charging, the cleared second moment recurrence and induction, and
the layer accounting inequality. The rank reduction, sampling
algorithm and complexity proof are written arguments. The
[finite test](../../scripts/check_layer_demand.py) computes the ranks directly
on binary subspace polymatroids, searches for lists by merging,
and checks the two pointwise error bounds and the expectations
for every sample at q = 1, 2, 4, 8. It does not simulate the
comparison-efficient recovery algorithm.
