# Nearly minimum covers without learning the offending pairs

[Leave two improving exchanges per outsider](STAR_DELETION.md).
A linear-comparison search finds a reduction to two spanning forests
with expected deletion cost at most 3a+b+εn when removing a rows
and b outsiders would suffice.

[Submodular costs](../batches/SUBMODULAR_PIVOT.md) allow rank charges and jointly optimised public choices with additive error.

A public graph proposes comparisons of n labels. Its hidden graph H
consists of the wrong proposals, with a public tie break. Only label
comparisons cost anything. Let τ be the minimum fractional cover cost
of H, with unit vertex costs.

**Theorem.** For 0 < ε ≤ 1 we can always return a feasible fractional
cover with expected cost at most (1+ε)τ on each input, in expected
O(n ε⁻² log(2/ε)) comparisons. For bipartite proposals we return an
actual vertex cover with the same bound. The cost guarantee is in
expectation, while coverage holds on every run.

The [pivot scan](PIVOT_COVER.md) alone gives a factor of two.
Its extra useful property is symmetry. Although the scan need only
report a set of victims, their probabilities are exactly the vertex
loads of a fractional matching. This gives a direction in which to
improve tentative cover prices. We never ask which pivot took a victim.

## One iteration

Take D the smallest power of two at least 13/ε. Keep one integer
aᵥ in [0,D] per vertex, initially zero. A cover needs a total of D
across each active edge. Freeze a for this iteration.

1. Start with all vertices available. For W = D, D/2, …, 1 in that
   order, run a fresh pivot scan on available vertices, using only
   proposals uv with W/2 < D−aᵤ−aᵥ ≤ W. This filter uses public data.
   Give each victim a payment pᵥ = W and remove it from availability.
   Keep the other vertices available even if they were pivots.
2. Set unpaid amounts to zero. Save the cover yᵥ = min(D,aᵥ+pᵥ)/D.
3. Raise a by three at every victim and lower it by one elsewhere,
   clipping to [0,D]. Discard the payments.

After D² iterations return the cheapest saved cover. In the bipartite
case choose the cheapest of the D roundings of that cover. For threshold
t = 1,…,D take left vertices with Dy ≥ t and right vertices with
Dy > D−t. Each vertex appears a fraction y of the time.

Indeed any deficient active edge either lost an endpoint earlier
or has a victim in its own band. In both cases the payment covers
the deficit. Capping at D preserves feasibility. Thus each rounding
covers every edge, regardless of how bad the tentative prices were.

## Why the payments are affordable

Condition on the whole past up to this iteration. Fix an optimal
fractional cover b/D with 0 ≤ b ≤ D and Σb = Dτ. Write V for the
set of victims. Immediately before a band, condition further on
all preceding bands. Give each active edge in the scan mass f equal
to the conditional probability that one specified endpoint takes the
other. Either direction gives the same probability by interchanging
their positions in the fresh permutation. At a vertex the incident
mass is its conditional victim probability.

Average these masses over preceding bands and sum over bands.
The resulting load at v is Pr[v ∈ V], since a vertex pays at most
once. Hence the total mass is at most τ by charging each edge against
b/D. In particular E|V| ≤ 2τ, with no factor for the number of bands.

In a band each edge contributes 2Wf to the conditional expected
payment. Since bᵤ+bᵥ ≥ D and the deficit exceeds W/2,

    2Wf ≤ 4f ((bᵤ−aᵤ) + (bᵥ−aᵥ)).

Summing with conditional expectations gives

    E Σp ≤ 4 E Σ_{v ∈ V} (bᵥ−aᵥ).                         (1)

The differences on the right may individually be negative. Counting
the two directions together is essential.

## Descent

Use Ψ = Σ ((aᵥ−bᵥ)² + aᵥ). A downward step changes a term by at
most −2(aᵥ−bᵥ), including at zero. An upward step changes it by at
most 6(aᵥ−bᵥ)+12, including at the cap. The linear term pays exactly
for the unit quadratic remainder of a downward step. Summing and
using (1) yields

    E Ψ' + 2D (E Σy − τ) ≤ Ψ + 12 E|V| ≤ Ψ + 24τ.

Initially Ψ ≤ D²τ. Sum over D² iterations and use nonnegativity of
the final potential. The expected cost of the best saved cover is
at most (1+25/(2D))τ. Each band costs expected O(n) comparisons.
All conditioning is for a fixed true order. No coins are reused
between bands or iterations.

Two extensions follow directly.

* For public positive rational vertex costs multiply each potential
  term and payment by its cost, and use the [ticket scan](TICKET_COVER.md).
  Its balanced edge masses give exactly the weighted version of (1).
  The comparison bound gains the ticket scan's price entropy factor
  in general, and stays unchanged if every active edge touches a
  maximum-cost vertex.
* For many unweighted graphs on the same labels, [share a permutation
  across graphs](PRICED_WITNESS.md#1-many-covers-one-charge-for-the-ground-set)
  within each band. Conditional on earlier bands the proposals are
  fixed and each graph keeps its marginal law. For fixed ε the expected
  total is O_ε(n + Σ τᵢ), since each band is a subgraph and an integral
  cover costs at most twice a fractional one by thresholding at 1/2.

## A test for a useful reference basis

Minimise with a reference basis B of rank r. Propose that b is cheaper
than e whenever B−b+e is a basis, b in B and e outside. Let ν be the
maximum number of vertex-disjoint wrong proposals. In this bipartite
graph τ = ν. Indeed a maximum matching lower bounds every fractional
cover. From unmatched left vertices follow unmatched edges to the
right and matched edges back. No unmatched right vertex is reached.
Unreached left and reached right vertices cover all edges and charge
exactly one endpoint per matched pair.

For a cover with row part A and outside part X, contract A. The rows
R = B minus A form a basis there. Every outside label e outside X
is spanned by cheaper rows in R, because its fundamental circuit
uses precisely the surviving exchange neighbours together with e.
This includes loops. Thus R ∪ X contains all contracted winners.
Its [majority margin](MAJORITY_CORE.md) is

    2|R| − |R ∪ X| = r − |A| − |X|.

The best margin using this rule is exactly r−ν. Indeed for fixed R
we must pay for all improving neighbours of R under this rule.
Our algorithm loses at most ε ν in expectation, even though it does
not learn the improving graph. Other span tests can give better lists.

Consequently it suffices on the dense nodes of the majority reduction
to find in expected linear comparisons a possibly random B with
E ν ≤ (1−δ)r for a fixed δ > 0. Use fresh coins with ε = δ/2
and d = ceil(2/δ) in that reduction. For example E ν ≤ 2r/3 and
ε = 1/4 give expected margin at least r/6. No matching or deficiency
certificate needs to be supplied with B.

Finding B is still open here. Even for the uniform matroid of rank
n/2, any fixed B can face all outside labels cheaper, making ν = r.
For this reason the cover algorithm alone does not solve optimisation.

## Checks

[Lean](../../LinearMatroid/PivotDescent.lean) checks the coordinate bounds,
edge charge, scalar amortisation, telescoping and final arithmetic
with expectations scaled to integers. The scan law, summation over
random bands and matroid reduction are written arguments.
[The exact checker](../../scripts/check_pivot_descent.py) enumerates all 16 subgraphs
of K₂,₂ and 625 price vectors at D = 4. It computes the joint law
of three fresh scans, testing feasibility, rounding, expected load and
the one-step potential bound. It uses explicit graphs for testing.
