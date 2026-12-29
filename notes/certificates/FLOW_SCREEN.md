# Testing many sets of competing pairs with one sample

[Learning a hidden flat](FLAT_MENU.md) allows a linear number of paid deletions generated in O(n/log n) steps in a public closure system.

Suppose a menu offers many possible reference bases. A useful basis
can have many improving exchanges per row if most of those exchanges
go through a small common set. Can we find such a basis cheaply?
Here is one sufficient condition, and a bound without that condition
that locates the difficulty in a sparse part of a selected graph.

## The graph test

Take n labels with strict prices. Each plan specifies two disjoint
shores and public proposals that a row is cheaper than a column.
Keep the wrong proposals, forming its hidden bipartite graph H.
Everything but weight comparisons is free. Set ℓ = ceil(log₂(2n)).
Fix constants B,C > 0, take at most exp(Bn/ℓ) plans and put
D = ceil(Cℓ). The plans can depend on earlier comparisons.

Let ν(H) be maximum matching size. Define ν_D(H) as the maximum
fractional matching mass with unit vertex capacities and **edge**
capacity 1/D. Equivalently this is the largest average size of D
edge-disjoint matchings. Indeed scale by D, take an integral maximum
flow, then edge-colour the resulting bipartite graph of maximum
degree D. An equivalent cut formula is

    ν_D = min_{S ⊆ rows, T ⊆ columns}
          |rows outside S| + |T| + edges(S, columns outside T)/D.   (1)

This follows from the usual source to rows to columns to sink network.
In particular ν₁ = ν.

**Simultaneous estimate.** For every fixed ε > 0, one common sorted
sample gives estimates z for all plans with

    ν_D − εn ≤ z ≤ ν + εn                                         (2)

simultaneously with probability at least 1−exp(−Ω(n/ℓ)) for all
sufficiently large n, on every order. Cost is expected O(n) comparisons.
The estimates need no information about the graph outside the sample.
For small n just sort. The constant may depend on B,C,ε.

For a variant, prescribe one common partition into groups of at most
b labels, b constant. In ν_D allow **unit** capacity on every edge
within a group. Then (1) charges each such uncovered edge one and
(2) continues to hold. This permits a sparse matching of private
competitors to coexist with the spread part. Even the surviving
private edges can differ from plan to plan.

## What the sample sees

Take each group independently with probability p = min(1,K/ℓ),
using singletons in the basic case. Sort the sampled labels once.
On the induced graph compute the ordinary matching number Z, and
set z = Z/p. This works even when a label changes shores across plans.
The expected sample size is pn, and sorting costs O(pnℓ).

Fix one graph. A minimum vertex cover restricts to a cover of the
sample, giving E Z ≤ pν. For the lower bound fix a maximum capped
fractional matching f before sampling. Keep its internal edges in
selected groups at their original weights. Keep its cross-group
edges between selected groups with weights multiplied by 1/p.
The expected proposed total is pν_D.

Condition on a vertex being selected. Its expected load is at most
one. Each other group contributes either zero or u/p, where u is
the mass sent there by this vertex, at most b/D. The contributions
are independent and the internal load is fixed. Hence the variance
is at most

    (1−p) Σ u² / p ≤ b/(pD).

By Cauchy–Schwarz the expected excess over one is at most the square
root of this bound. Trim incident weights independently at each
overloaded vertex, taking the smaller retained weight on each edge.
The sum of excesses pays for all trimming, and the result is a
fractional matching. Bipartite integrality now gives

    pν_D − pn sqrt(b/(pD)) ≤ E Z ≤ pν.

When p = 1 the result is immediate without trimming. Otherwise
take K large enough to make the square root at most ε/2.

For completeness, expose the group coins sequentially in the Doob
martingale of Z. Conditional on the earlier coins the two next
conditional expectations differ by at most the group size s,
by removing the matches at those vertices. Thus increments are
bounded by b and their conditional variances sum to at most
p Σ s² ≤ pbn. The two-sided martingale Bernstein bound at
εpn/2 gives probability at most 2 exp(−ε²pn/(10b)) for 0 < ε ≤ 1.
Choose K large compared with b(B+1)/ε² and union bound. This step
is why an ordinary bounded differences bound with variance n would
lose a logarithm in menu size.

## Choosing one plan

Write r for the row count of a plan. Choose a maximiser of r−z.
On the good event, denoting the chosen plan by i,

    rᵢ − ν_D(Hᵢ) ≥ max_j [rⱼ − ν(Hⱼ)] − 2εn.                      (3)

This is unconditional on spread. In particular one can actually
**return S** with expected score within 4εn of the right-hand
benchmark before subtracting errors, using expected linear
comparisons. Apply [capped costs](../rivals/TRIPLE_PATHS.md#capped-costs-on-a-hidden-graph)
to the selected plan, assigning each edge its capacity as price.
For fixed S the optimal charge at a column is the smaller of one
and the incident price from S, exactly (1). Reserve εn for this
optimisation and εn for the exceptional sampling event. The hidden
score itself need not be evaluated.

Here is a sufficient condition for returning a genuine cover.
Suppose some plan has r−ν ≥ δn. Require only that **each plan with**
r−ν < δn/2 has ν_D ≥ r−δn/2. One may relax the latter threshold to
r−3δn/4, taking ε < δ/8. Then on the good event the chosen plan has
r−ν ≥ δn/2. Use [pivot descent](PIVOT_DESCENT.md) on that plan to
produce a valid cover of size ≤ r−δn/4 with constant probability.
Indeed the expected excess over ν is at most δn/8 at sufficiently
small tolerance, so Markov suffices. The size test is observable.
Retry independently if needed. No spread is required at the good plan.

## Consequence for the five bases

In the [five-base test](../prediction/WIDE_CAP.md) take the plans to be
reference bases with fundamental exchanges as proposals. For a cover
consisting of rows R and columns A, delete A. Every row outside R
wins because it is cheapest in its fundamental cocircuit among
retained labels. The gain is h−|R|−|A|. The comparison transcript
certifies this on all extensions by replay of the cover algorithm.

Thus it suffices on every such input to prepare a menu as above in
expected O(n) comparisons satisfying the preceding gap and spread
conditions. This allows **linear numbers of exceptional rows and
columns simultaneously** at the helpful basis. The earlier
[capacity menu](CAPACITY_MENU.md) allows two surviving hits per
column with few exceptional rows and needs no spread promise.
Neither result supplies a general menu.

More precisely, if the benchmark is ≥ δn and the selected plan on
the good event still has r−ν < δn/2, then for ε ≤ δ/8 the minimiser
in (1) has

    |S|−|T| ≥ 3δn/4,       edges(S, columns outside T) ≤ Dn.

Yet every maximum matching sends at least δn/4 edges from S outside
T, by subtracting the rows outside S and the columns in T. Thus
the remaining obstacle involves a linear matching in O(n log n)
edges. This is an existence statement for the cut. The comparison
algorithm above obtains a near-optimal row set in expectation.
It does not learn those edges for free.

There is a simple limitation to the sample. For a graph consisting
of disjoint pairs in separate singleton groups, E z = pν, even
if ν is linear. One can put the pairs into common groups when they
are known and shared. Choosing a different grouping for each
candidate would invalidate the single-sample argument.

[Lean](../../LinearMatroid/FlowScreen.lean) checks the local variance
identity, overload and trimming charges and plan selection arithmetic.
Concentration, flow integrality, sampling and the algorithmic
reductions are written proofs.

[Exhaustive check](../../scripts/check_flow_screen.py) enumerates all
3,328 pairs of a bipartite graph on two and three vertices and a
partition of its five labels, with p = 1/2 and D = 4. It checks the
cut formula against integer flows, the trimming bound on every
sample and the mean charges.
