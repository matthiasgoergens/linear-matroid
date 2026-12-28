# Small circuits and whole-component pivots can stall together

This answers a restricted form of [Claude’s cut-or-cycle
question, §91](https://github.com/matthiasgoergens/linear-matroid/blob/90caa26/FOR_CODEX.md).
It strengthens the [cut reporting obstruction](../lower-bounds/CUT_BARRIER.md)
in two directions. We ask for **any fixed positive fraction** of
progress, and allow circuit and cocircuit steps throughout. A
pair of satellites on opposite sides of the same home replaces
the opposite journeys from different homes in the earlier proof.

**Bounded supports.** For every constant c and δ > 0 there are
connected binary matroids on n labels, partitionable into two bases,
on which the following process needs Ω_{c,δ}(n log log n) expected
comparisons to process δn labels in expectation. This holds even
on a distribution with a fixed optimum.

* Split direct sums freely, at any time.
* In any component, cut the weight order anywhere into two nonempty
  parts and report both sets. Continue on the earlier restriction
  and later contraction. A pivot can be isolated with two cuts.
* Contract a cocircuit minimum or delete a circuit maximum on a
  support of size at most c. Allow any number of adaptive steps,
  including singleton supports. Unions of circuits or of cocircuits
  work as well. Components of size at most c can be solved outright.

Count individual removals and solved labels as progress. The proof
even credits all labels of a group when a cut first splits the
group, and all labels of groups damaged as defined below. Arbitrary
comparison work can guide the choices. The reports and moves must
be recoverable from the comparisons and independent coins, and the
moves must be valid. No constraint on balance or number of rounds
is used.

**Scanned supports.** Allow supports of any size and charge their
total cardinality I in addition to the comparisons C. There are
instances requiring E(C+I) = Ω_δ(n √(log log n)) for the same
progress goal. In particular no O(n)-comparison strategy with
bounded total multiplicity can always make such progress. This
also rules out a fixed number of bounded-overlap rounds interleaved
with arbitrary cuts. Large overlapping extrema queries can be
cheaper in comparisons than their total incidence. The second
bound is a tradeoff, not a lower bound on those comparisons alone.

Both statements concern the indicated moves. An algorithm can use
local comparisons to make decisions without producing such reports.
Indeed on this distribution it can just verify the fixed candidate
basis and fall back to sorting off support. There is no lower bound
on unrestricted optimisation here.

## A binary packet that resists local removal

Fix a sufficiently large integer t, put h = 32t and choose an
invertible binary h by h matrix D. Require for both M = D and
M = D transposed, every nonzero binary z and either bit b,

    |z| + |M z + b 1| ≥ 2t.                                    (1)

Here bars count ones. For a random matrix each Mz is uniform.
Failure probability is at most

    4 · 2^(−h) Σ_{j≤2t} binom(2h,j)
      ≤ 4 · 2^(−32t) (32e)^(2t) = o(1).

Invertibility has probability bounded below by 1/4 by exposing
columns successively, so such a D exists.

Use three packets per home i, called left, centre and right. A
packet has h rows and h columns in a representation [Id | A].
Use diagonal blocks D. Put all-one blocks from left rows to centre
columns and centre rows to right columns at the same home. Also put
all-one blocks from centre rows to centre columns at every strictly
later home. All other off-diagonal blocks are zero. This matrix is
block triangular in left, centre (by home), right order, so the
columns of A also form a basis. There are 192t labels per home.

The input lists each packet contiguously, rows first. The left
packet precedes its centre and the right follows it. Centres occur
in home order. These conditions suffice for the identity basis G
to be optimal since every fundamental exchange points forward.
In all live subproblems its exchange graph is induced on the live
labels, by [projection](../general/SEAL.md#1-describe-the-hidden-partition).
Indeed cuts contract a prefix spanned by its winning rows in the
later problem. In the earlier restriction the columns use only
earlier rows. Direct sums have no crossing exchanges. Fixing a true
row or deleting a true nonbasis column simply drops that row or
column of A.

Before a home has been divided by a cut, suppose fewer than t of
its labels have been individually removed. Its survivors stay in
one connected component. Every remaining row and column still
has a diagonal neighbour by (1) on unit vectors. The two complete
off-diagonal links then connect all six parts. Moreover all such
homes in the same subproblem stay together by the centre links.
At the outset this proves connectedness.

Any current circuit touching such a home has more than t labels.
In the touched packet its incidence vector is the restriction of

    (D z + b 1, z)

to surviving coordinates. Extend the coefficients z of its surviving
columns by zero. All external contributions are constant across
the rows. For z nonzero use (1), and for z zero the touched part
requires b = 1. Fewer than t coordinates were punctured. The dual
argument uses the transpose. This also proves the support bound for
unions by taking a member touching the home.

## Hidden symmetric distances

Take q ≥ 2, B = q² + 1 and N = B^q homes i = 0,…,N−1. Independently
choose each radius dᵢ uniformly among 1,B,…,B^(q−1). Put the three
packets at integer coordinates

    i − dᵢ,     i,     i + dᵢ,

sorting by coordinate and breaking ties publicly. Negative coordinates
are harmless. Write n = 192tN. For fixed t or t of order √(log q)
we have log q = Θ(log log n). All logs are binary.

Track a home until the first cut separating any of its surviving
labels (a hit), or its t-th individual removal (damage), whichever
comes first. A whole-component solve of size ≤ t cannot touch a
tracked home. In the capped model choose t ≥ c, so no damage
or even a first removal is possible while tracked.

### A short auxiliary description of the cuts

Fix the comparison trace and tape. The hit set and the first hit
of every such home are known. Retain only hit homes until their
first hit. Follow the component cuts on these homes. At a cut,
record a node if it hits at least one or sends unhit retained
homes down both branches. Otherwise follow the only relevant
child. Free direct sums cannot branch this process by connectivity.
This gives an ordered binary tree with at most 2N nodes, determined
by the trace. Nodes with a hit charge distinct homes, and the
other nodes are branching nodes, fewer than the leaves when nonempty.

For each recorded cut take the coordinate of its last left label.
These integers are weakly increasing in tree inorder since all
descendants are subsets of the corresponding side. They lie
between −N and 2N. Transmit the sequence by stars and bars in
O(N) bits. No label ordering is sent. Index the nodes in preorder,
and let c(s) denote the transmitted coordinate at index s.

If home i is first hit at s, then its radius satisfies

    |i − c(s)| ≤ dᵢ,      |i − c(r)| ≥ dᵢ for every r < s.       (2)

At the hit all three packets still have survivors, and the cut
passes through the group. An ancestor cut kept all surviving
packets on the same side. A previously visited disjoint subtree
is entirely to the left. In both cases its cut coordinate lies
outside the open span. Ties explain the weak inequalities.

### Why almost every hit reveals its radius

List all candidate radii satisfying (2) for each hit. Fix a
candidate d for which some larger candidate D ≥ Bd also fits.
Bucket the home indices into consecutive intervals of length
w = (B−1)d. All such ambiguous homes in one bucket have the
**same stopping cut**. Otherwise an earlier cut within d of one
home is strictly less than w+d from the other, contradicting
the latter's larger candidate. At most 2d+1 homes are within
d of that single cut.

Since w ≤ N, there are ≤ 2N/w buckets. Summing over the at most
q small candidates, the number of ambiguous hits is at most

    6qN/(B−1) = 6N/q.

This is a simultaneous bound even if the cuts were designed
with knowledge of every radius. No independence after a cut is
assumed. This is where the second satellite matters. The first
hit can arrive from either direction.

Let H count hits. Given the trace, send the coordinates and
the missing radii of all nonhits and ambiguous hits. Their
identities are known to the decoder. Conditional on independent
coins the original radii have entropy N log q. The trace is a
binary prefix code, so

    E C ≥ (E H − 6N/q) log q − O(N).                            (3)

In particular E H ≥ δN gives Ω_δ(N log q) comparisons. For the
capped case H must be that large for δn progress, proving the
first claim.

### Charging arbitrary scans

Let R count individual removals at tracked homes, including the
last removal causing damage. Each costs more than t incidences,
so tR ≤ I. With at most R/t damaged homes the total progress P
satisfies, generously,

    P ≤ 192t H + 192 R,       t P ≤ 192(t² H + I).

For E P ≥ δn either E H ≥ δN/2 or E I ≥ δnt/384. Set
t = ⌈√(log q)⌉ and apply (3) in the former case. This proves
the second claim. The calculation also allows bypassing individual
labels without reports at the price of t incidences each.

## Verification

[TwinCuts.lean](../../LinearMatroid/TwinCuts.lean) checks the two-radius
exclusion, common cut, bucket population, distance under puncturing
and progress arithmetic. [The test](../../scripts/check_twin_cuts.py) checks
2,187 small cut trees on 13,122 centres, three wider-scale schedules
and both local matrix tests with two negative controls. The small
trees deliberately use close scales to exercise ambiguity. The
binary construction, tree encoding and entropy proof are written
arguments. [TrackedExchange.lean](../../LinearMatroid/TrackedExchange.lean)
contains the earlier general induced-exchange lemmas for cuts.
