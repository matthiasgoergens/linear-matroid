# Many dense assignment regions with sparse links

Here is an exact linear-comparison result in which both the induced
matching number and the average degree of a transversal presentation
can be large. It uses [public gap blocks](../general/GAP_LOCALIZATION.md)
to reduce the dependence on induced matching size from one logarithm
to a power of a double logarithm.

## Example

Put any number of jobs and slots at each node of a bounded-degree
tree. A job may use a prefix of the slots in its own node and a
prefix at each neighbouring node. Use public slot lists, which may
be different for each ordered pair of nodes. Allow a linear total
number of arbitrary extra eligibility edges within or between
neighbouring nodes. More generally, on each ordered pair allow
any eligibility graph of bounded induced matching number besides
the extras. A bounded number of completely unrestricted extra
prefix lists **global to the system** is also allowed.

With n priced slots, select a maximum assignment of minimum total
occupied slot cost in expected O(n) comparisons, on every strict
input. There is no bound on depth, number of nodes, or number of
vertices per node. Empty nodes are allowed. The result holds on
minors and duals at the original size scale. Non-comparison work
can be exponential. The costs attach to slots, independently of
which job uses them.

In particular one may put a large staircase in each of many
regions, with arbitrary sparse interactions between adjacent
regions. Separate local optimisation would not respect competition
across their boundaries.

## A sufficient condition on arbitrary matroids

Here are the precise assumptions used by the predictor. They help
separate the price step from the assignment argument. Fix
δ = 1/100000. On each m-label dual minor (including primal minors)
of an n-label input, put X = n/m, skipping empty tasks. Allow the
following public data, fixed without seeing the order.

1. A graph D on live labels of degree at most 2^b.
2. A constant number of partitions of the labels. For each basis,
   in each part specify a subgraph of its fundamental exchanges
   with induced matching number at most t. The graphs may depend
   on the entire basis. Orient exchanges from winners to losers.

For every pair of orders P,Q suppose we can pair the differences
of their optima, missing at most 2δm labels on the first side,
by exchanges feasible at **both** bases. Each pair must be in D
or one of the specified graphs at the first basis. Suppose

    b + log₂(2+t) ≤ C X^c                                         (1)

for fixed positive constants C,c. Then exact minimum basis takes
expected O(n) comparisons. Data for one minor need not agree with
those for other minors. As usual strict tie breaking is public.

### Proof

Use [gap localisation](../general/GAP_LOCALIZATION.md) once per
partition, with the 2^m candidate masks as a joint menu within
that partition. Choose tolerances summing to δ. This costs expected
O(m) comparisons. Add cliques on all returned blocks to D, making
a public graph D' with

    log₂(2 + maximum degree of D') = O(1 + b + log₂(2+t)).

For each fixed P there is an exceptional set Z₀(P) of expected
size at most δm covering all uncertified marked edges outside D'.
It works for **every** Q still possible, even if Q is selected
using the comparison results. Every pair in the hypothesis reverses
because it is an exchange at both optima. Consequently all but
2δm + |Z₀(P)| of the required pairs are in D'.

Now use [adaptive balls](ADAPTIVE_BALLS.md) with D' and the full
exchange graphs restricted to D'. The randomness in Z₀ requires
care. A pointwise error bound conditional on this first transcript
has not been proved. Instead fix a prior on orders **before** the
gap comparisons. Include their transcript and coins in every
subsequent conditioning. Conditional on that transcript use the
partition construction and the overlap learner on D' with fresh
coins. Those steps apply to every P at the leaf and need no
matching hypothesis. At the stopped posterior draw Q, apply the
matching hypothesis. The first loss in step 3 of the balls proof
is now at most 3δm **after averaging over the first transcript**.
The other terms are unchanged. Thus prior mean misses are at most

    (3 + 10 + 1/2 + 1) δm < 15δm.

A uniform prior mean comparison budget is
O(m log₂³(2 + b + log₂(2+t))). The finite minimax argument with
comparison penalty δ in units of that budget gives expected misses
at most 16δm < m/96 and the same order of cost on each input.
Only now do we invoke [fresh repair](../repair/PREDICT.md).
By (1) the prediction cost is O(m log₂³(2+X)), hence
O(n^(1/100) m^(99/100)). The at most three children have conditional
expected total size at most 31m/32. Concavity gives contraction
factor 3^(1/100) (31/32)^(99/100) < 1, proving the claim.

For a single dense region H together with residual graph F in
[dense assignment](DENSE_ASSIGNMENT.md), the same calculation
improves its general expected comparison estimate to

    O(n log₂³(2 + B/n + log₂(2+t))),

where t is the induced matching number of H and B is the sparse
toll there. Indeed use b = ⌈B/(δm)⌉ and bound the logarithm at m
by the logarithm at n plus log₂ X. One can take the better of the
two estimates. For large unrestricted t the general matroid solver
can still be preferable.

## Separating a presentation at the current accuracy

Use the bipartite slot-job graph, first restricting to a common
maximum assignable set of at most n jobs. At each m allow a new
decomposition. Designate a global dense edge set H₀ and put
the remaining edges into H and F. Require

* H₀ has induced matching number at most t.
* F has toll B = n + Σ_v ⌈log₂(1+deg_F(v))⌉ ≤ C m X^c.
* Removing at most δm **vertices** from H ∪ F leaves components
  in each of which the restriction of H has induced matching
  number at most t.

Require log₂(2+t) ≤ C X^c, enlarging c if needed. Vertex removal
is only a statement about paths. We do not alter the optimisation
problem or assume either assignment avoids those vertices.

For each candidate basis of the minor use the canonical matching
of its lift. Write R for reachability by vacancy moves on the
**original** graph and f for the slot assigned to each job. Use
the marked relation from [dense assignment](DENSE_ASSIGNMENT.md)
on H₀ in one global group. For each surviving component U use
the relation on H restricted to U, restricting the live endpoints
to U as well. These components form a second partition, with
singleton groups for removed live slots. In either construction
the relation for a designated edge set J is

    x R a,    J(a,j),    f(j) R y

for some slot a and job j. Its induced matching number is bounded
by that of J. The reachability factors may run outside the component.
Transpose on dual calls. The relations are computable from the
basis without any comparisons.

Superpose the two canonical assignments. Pairs using an H₀ edge
are marked globally. At most δm of the remaining vertex-disjoint
alternating paths touch a removed vertex. Every other path lies
in one component. If it uses H, including on an old matched edge,
it is marked there. The remaining paths use F only. Charge them
by the sparse toll. At most δm have cost above b = ⌈B/(δm)⌉.
The others are in the public graph of F walks of cost at most b,
of degree at most 2^b. This verifies both the matching hypothesis
and (1). This argument also allows arbitrary sparse links between
regions when the stated component condition holds.

### Checking the tree example

Take the global prefix lists as H₀. Put the local dense graphs in
H and the extra edges in F. Let Δ ≥ 2 bound the tree degree.
Root the tree. For

    L = ⌈2n/(δm)⌉

remove all slots and retained jobs in the cheapest residue class
of depth modulo L, measuring cost by vertex count. At most 2n/L
vertices are removed. Each remaining component of H ∪ F is confined
to a subtree of height below L with at most (Δ+1)^L nodes. Thus
H there is the union of at most (Δ+1)^(L+1) graphs of bounded
induced matching number. Induced matching number is subadditive
under edge union, by assigning each edge to one supplying graph.
Hence log₂(2+t) = O(X), while B = O(n). This proves the example.

The same depth deletion works for a fixed-dimensional grid of
regions. Delete the least occupied layer residue in each coordinate
using L = ⌈2dn/(δm)⌉ for dimension d. Remaining components lie
in boxes of at most L^d nodes. The tree case is useful because its
component size can be exponential rather than polynomial in X.

## What is checked

[Lean](../../LinearMatroid/AssignmentRegions.lean) verifies the
component and old-edge implications for assignment walks and the
local-to-public edge dichotomy under the coverage and toll
hypotheses. It uses the walk definitions of
[DenseAssignment](../../LinearMatroid/DenseAssignment.lean).
[Gap accounting](../../LinearMatroid/GapLocalization.lean) and the
[overlap potential](../../LinearMatroid/AdaptiveBalls.lean) have
separate Lean proofs. The matching construction, probabilistic
composition, separator application and full algorithmic theorem
are written proofs.

There is no separator theorem here for arbitrary graphs of regions.
For general matroids even the existence of an almost full matching
of symmetric exchanges is an additional hypothesis.
