# Local votes from exchanges

The [regional sampler](REGION_VOTES.md) needs small local optimisation
problems whose answers usually agree with global membership. Bounding
their error by connectivity can charge every label. We can instead
test whether a local improving swap could also improve the global
answer. This gives an expected linear comparison bound for a class
of instances with interchangeable labels and few minority decisions.
Labels in one group can have completely different weights.

## An exchange test for arbitrary matroids

Fix the global minimum basis G in a strict order, a row R carrying
any matroid K, and A = G ∩ R. Choose **any** basis C of K. Write ν
for the longest list of disjoint pairs (yᵢ,xᵢ) satisfying

* yᵢ belongs to C ∩ A and xᵢ lies outside C ∪ A in R,
* C − yᵢ + xᵢ is a K-basis,
* G − yⱼ + xᵢ fails to be a global basis whenever j ≥ i.

The definition uses no weights. For the actual local optimum Y,

    |Y △ A| ≤ |C △ A| + 2ν.

Indeed [match](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
C − Y to Y − C by improving exchanges at C, using an auxiliary
order putting C first. Each pair increases the error by at most
two, and increases it only if the removed label was in A and the
added one outside A. Sort just these harmful pairs by increasing
cost of xᵢ. For j ≥ i we have xᵢ no dearer than xⱼ, strictly
cheaper than yⱼ. Global optimality forbids all the indicated
exchanges. This proves the bound. For a uniform row, all added
labels precede all removed labels, so the missing exchanges even
form a full rectangle.

The witnesses C may depend on G. To design rows without comparisons,
minimise the right side over C for each row and each possible G
separately. In the [fractional row programme](REGION_VOTES.md#fractional-rows)
impose one linear inequality per possible G bounding the weighted
sum of those minima. One can restrict G to bases satisfying a
minority promise. This is a finite test in the comparison model.

## Scattered summands of a group rank function

Partition n physical labels into groups of sizes dᵢ. Write U(Z) for
the union of the groups indexed by Z. For a normalised, increasing,
integer submodular function F, impose

    |I ∩ U(Z)| ≤ F(Z)    for every Z.

Assume a slot presentation as follows. Make t copies of every label,
t a positive integer. Partition these slots into rows, each with its
own arbitrary matroid, with no repeated physical label within a row.
Let N be their direct sum. Require

    rank_N(slots in groups Z) = t F(Z)    for every Z.

Rows may have entirely different structures. Only their ranks on
unions of whole groups have to add up correctly. For t = 1 this
construction takes a direct sum and allows arbitrary reassignment
of labels within each group before testing independence.

**Claim.** Solve each row on the original keys. If cᵢ labels of group
i belong to G, set k = Σᵢ min(cᵢ,dᵢ−cᵢ). Then the sum of row errors
divided by t is at most **2k**.

Here are the structural details. The physical constraints define a
matroid. For a feasible set, tight group sets are closed under
union by submodularity. If no element of a larger feasible set can
augment it, the union of the blocking tight sets covers every new
element. Inside that union the larger set cannot have more labels,
and outside it has no new labels, a contradiction. A maximal set
attains F(all) since outside the union of all tight sets every label
is taken and adding group i increases F by at most dᵢ by the slot
identity and submodularity.

Make t requests per member of G, each requesting any slot in its
group. They admit distinct representatives independent in N. Indeed
any subset of requests touching groups Z has size at most t F(Z),
the rank of its neighbourhood. To recall the independent
representatives argument, induct on the number of requests.
For a nonempty proper subset attaining equality, serve it first
and contract its representatives. They span its neighbourhood, so
the remaining inequalities follow by adjoining that subset to
each remaining test. Otherwise serve one request by any nonloop
and contract it. Every nonempty remaining test had at least one
unit of slack. This also handles a single request.

The representatives form a basis C of N by total size. Now every
row exchange at C removing a copy of a global winner and adding a
copy of a global loser lifts to a legal physical exchange. Indeed
the new slot basis satisfies all the group rank inequalities.
For a cut whose count increases, the old physical count c satisfies

    t c + 1 ≤ t F(Z),    hence c + 1 ≤ F(Z).

The other cuts remain feasible. Thus ν = 0 in every row. Within
group i the copies of G and the assigned slots C are two subsets
of size t cᵢ in a universe of size t dᵢ. Their distance is at most
2t min(cᵢ,dᵢ−cᵢ). Sum the exchange bound and divide by t. The
algorithm never computes the representatives.

## Comparison consequence

Write H = 1 + log* n, L = ⌈H log₂(2H)⌉ and P = ⌈L(1+log₂ L)⌉.
We may discard arbitrary rows provided every group i satisfies

    Σ_visible rows min(number of its slots in row, dᵢ/L) ≥ t dᵢ/2.

Give visible rows weight 1/t. Each label has total weight at most
one. The [seven passes](REGION_VOTES.md) have expected solver
volume at most 14n/L and expected error at most 841k. The
[general solver](../general/FUTURE_TREES.md) and
[mask repair](../repair/SAMPLE_POTENTIAL.md) therefore give exact
optimisation in expected **O(n + Pk) comparisons**, linear when
k = O(n/P). Neither the promise nor k is needed for correctness.
The volume bound charges only the sampled minors. Solving all rows
would lose the factor L.

For example take a copies of an arbitrary matroid on group names,
one label per group in each copy, a ≥ L. Allow free reassignment
inside groups. For a uniform operand of rank m/2 on m even names
the physical problem is uniform of rank am/2. Each row has
connectivity m for a ≥ 2. In fact **every** row of size at most
half the ground size has connectivity equal to its size. Larger
rows have capped mass at most n/L each and total row weight at most
two, so for large L the connectivity programme costs Ω(n).
The exchange test pays zero on unanimous instances. Uniform selection
already has a direct linear algorithm. The point is that the same
argument allows unrelated nonuniform operands.

The small-minority condition is real. A row of two slots consisting
of a loop and a coloop in the same group becomes physical rank one
on two labels. If the loop label is cheaper the error is 2 = 2k.
Repeating these rows with separate groups demonstrates tightness of
the error inequality alone. How can we find dispersed rows for
general matroids without the group symmetry or a minority promise?

[Lean](../../LinearMatroid/RegionExchanges.lean) checks error transport
given a matching, the triangular obstruction, lifting each inequality
and the minority arithmetic. The representative argument, matching
existence and sampling reduction here are written proofs.
A [regression](../../scripts/check_region_exchanges.py) checks all
720 orders on each of 100 six-label binary slot systems with two
layers, including 15,442 cases of positive equality.

[Restricted reassignment](REGION_SLOTS.md) replaces full interchangeability
by a neighbourhood condition and gives a cycle obstruction.
