# One pilot and unordered nominees

[Any nominee in a four-set](ANCHOR_BRIDGE.md) can serve as the threshold for all of its tests, with at most four rounds of shared minima.

The [ordered construction](ANCHOR_LINKS.md) uses five pilots for
four-row witnesses. We can use **one**, skip the nominee sort and
skip all price tests for nominees that occur just once. The trade
is that we also use three-row releases in the residual matroid.

## Statement

Fix a basis B of q rows and a strict cheap-first order. As usual
F(T) is the free greedy answer after contracting B − T. It grows
with T and has size |T|. Write Uₕ for its union over |T| ≤ h.

Sample R from B independently at rate p > 0. Obtain C = F(R) and
the labelled nominations zᵢ in F(R+i) − C for i outside R.
For now assume we know which members of C precede each nominee
occurring at least twice. There is a comparison-free construction
of a pair list E such that

    U₄ ⊆ ⋃_{|D|≤3} F(R ∪ D)  ∪  ⋃_{e∈E, |D|≤2} F(e ∪ D)
    expected |E| ≤ 6q (p⁻³ − 1).

Coverage is deterministic. For the first union, contract C and
use B − R as reference in the [residual](RELEASE_FOLD.md), retaining
C separately. Thus [three-row colouring](COLOUR_COUNTS.md) and
[group colouring](GROUP_COLOURS.md) apply to the two terms for
partial progress. One can restart on an oversized list using twice
the expected bound as cap. These are unions to target, not answers
we have to enumerate.

## The construction

Against the basis (B − R) ∪ C, write S(z) for the unsampled rows
that can be replaced by z, allowing self-replacement. This is an
unweighted test. The cheapest replacement for i is zᵢ, by contracting
C and freezing the other unsampled rows. In particular i ∈ S(zᵢ)
and j ∈ S(zᵢ) implies zⱼ ≤ zᵢ.

Scan all four-sets J outside R in any fixed order. Skip J if a
pair in it was already listed. Otherwise apply these tests.

1. Require |J ∩ S(zᵢ)| ≥ 2 for every i in J.
2. Call i a candidate if every j in J ∩ S(zᵢ) nominates zᵢ.
   For each candidate put Kᵢ = {c ∈ C : c < zᵢ}. Require that i
   raises original rank over (B − J) ∪ Kᵢ ∪ {zᵢ}.

If J passes, list all six pairs. No two accepted sets share a pair.
Every row of earliest nominee in J is a candidate, since all
nominees on its support are at most its own. Test 1 therefore
ensures that every candidate belongs to a repeated group.

Test 1 matters even for sets that could never be witnesses.
Requiring only that *some* nominee repeats could leave the true
earliest row untested, invalidating the size proof.

## Coverage

Take x outside the first union and a minimal J of size at most
four winning x. Necessarily |J| = 4 and J misses R. Also x wins
after adjoining R and loses on restoring any one row of J. Thus
J is minimal both originally and in the residual.

Every zᵢ for i in J is strictly cheaper than x. Equality puts x
in the first union. If zᵢ comes later, take the prefix P through x.
In the [row rank](LINK_PEEL.md) f_P the marginal of i over R is
zero. It stays zero over R ∪ (J − i) by diminishing returns. This
holds also just before x. Subtract the two equalities. The unit
jump for x persists after restoring i, a contradiction.

In the residual, if S(zᵢ) met J only at i then the cheaper zᵢ
would span i with the frozen rows. This contradicts essentiality
of i for x. Hence test 1 passes. In the original matroid all of
Kᵢ ∪ {zᵢ} precede x. Essentiality there gives test 2 even for
every row in J. So some listed pair hits J.

## Why greedy packing is small

Charge each accepted J to one row i of earliest nominee, breaking
ties by row index. This order is used only in the proof. Every row
of J is eligible at i in the terminology of
[anchor links](ANCHOR_LINKS.md#how-to-select-the-pairs). Thus test 2
at i is exact with the entire prefix through zᵢ. The triples
J − i charged to i are disjoint and span i in the row matroid at
that prefix, while R does not.

For k such triples, consider the last prefix admitting k disjoint
spanning triples for i anywhere on the rows excluding i. This
prefix and k witnesses there can be fixed before sampling. Row
marginals increase with prefix length, so R still does not span
i there. It missed at least one row of each fixed triple. Hence
the chance of k or more charges is at most (1 − p³)^k. Summing
from k = 1 gives the stated bound. The same proof for h ≥ 2 uses
h-sets, residual releases of size h−1 and at most
binom(h,2) q (p^(1−h) − 1) expected pairs.

## Choosing between pairs and comparisons

For each distinct z let d(z) count its nominators. We can list
all binom(d(z),2) pairs in that group up front and then skip
learning its predecessors. Alternatively, collect the union A(z)
of the C labels needed for its candidate tests across four-sets
passing test 1. Use the component of i in the incidence graph on
J and C ∪ {z}, with supports taken against **B** here, as in
[local reconstruction](NOMINEE_GAPS.md). Components use disjoint
basis parts after freezing B − J, so dropping other components
preserves the rank difference. All these requests are structural.

Choosing the cheaper option independently adds at most

    Σ_z min{binom(d(z),2), |A(z)|}

pairs and comparisons combined. The packing estimate still holds
for the sets left over. For example, bounded group sizes suffice
with no predecessor queries at all. Even unbounded groups cost
linear overhead if a bounded number of them account for all but
a linear sum of squared group sizes.

Two costs remain open in general. The displayed sum may be large,
and purchasing the pilot answer has to be paid for out of the
eventual progress. Reducing p makes the pilot cheaper and the pair
budget worse. This argument alone does not give a linear bound for
general matroids.

[Lean](../../LinearMatroid/UnorderedAnchors.lean) proves the
shortening step, the resulting dichotomy for arbitrary local tests
and the minimum-date implication given support conditions. The
support argument, packing and expected cost are written proofs.
[Checks](../../scripts/check_link_peel.py) exercise every pilot on
90 small inputs over three fields, including reconstruction at
the charged row for accepted sets even when they are not witnesses.
