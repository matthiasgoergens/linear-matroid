# One deterministic sample for nearly exponential menus

[Sorted sample conflicts](CHAIN_CONFLICTS.md) give deterministic constant-fraction
prediction for log L = O(n/log n) with adaptive probes after sorting.

Fix any 0 < α < 1. For **every matroid**, let a public menu contain
L bases with log₂ L ≤ n^α. Before seeing any weights we can choose
one set of O(n/log n) labels such that sorting it leaves the
surviving bases at Hamming distance O(n/P) from one another, where

    P = b(1+log₂ b),    b = 1+log₂(1+log₂ n).

A candidate survives if all its feasible exchange comparisons inside
the sample point the right way. This diameter bound holds for **every**
sample order. The sample depends only on the unweighted instance
and menu. Thus a listed optimum permits expected O(n) comparisons
for exact recovery by [one-shot repair](../repair/REPAIR_FRONTIER.md).
For any fixed positive error fraction, the prediction itself is
deterministic and costs O(n) comparisons.

**Scope.** The earlier [shared sample](../sampling/SHARED_SAMPLE.md) already
handles larger lists on each fixed input with a fresh random sample.
For example log L = O(n/(P log² n)) suffices for expected linear
exact recovery by the same repair. [Threshold lists](THRESHOLD_LIST.md)
also give constant-fraction prediction at log L = O(n/log n).
Here we prove the stronger quantifier order for the sample. The
same deterministic preparation works against an order chosen
*after* seeing the sample. The final repair still uses randomness.

## A bound on directed girth

Let 0 < a < 1. In an oriented graph on m ≥ 2 vertices without
directed cycles of length at most 2r, the maximum size of an
induced acyclic subset is at least m^a provided

    a^r log₂ m ≤ 1/4.                                         (1)

**Proof.** Otherwise take a smallest induced counterexample, on
s ≤ m vertices. All proper nonempty induced subgraphs satisfy the
bound with the same a. Fix a vertex v and let S be any nonempty
subset and T its closed out-neighbourhood. There is no edge from
S to the complement of T. Thus acyclic subsets in S and outside T
can be combined, placing the latter first. For S proper we get

    s^a > |S|^a + (s−|T|)^a
        ≥ |S|^a + s^a (1−|T|/s).

The last inequality uses z^a ≥ z on [0,1]. Consequently

    |T|/s ≥ (|S|/s)^a,

also true for S full, and equally for closed in-neighbourhoods.
Starting at v, after r steps both directed balls have size at least
s / s^(a^r) ≥ s / 2^(1/4) > 3s/4. Their intersection contains a
vertex other than v since s ≥ 2. This gives a closed directed walk
of positive length at most 2r, hence a prohibited cycle. ∎

## Use the rank constraint twice

Take two bases at exchange distance d and pass to disjoint bases X,Y
of their common minor of rank d. Direct each feasible exchange from
the label it removes to the label it inserts, in both bases. Pack
vertex-disjoint directed cycles of length at most 4r until maximal.
Suppose t vertices of each side were removed. On the remaining X
vertices draw an arrow for each directed two-step connection via a
remaining Y vertex. This digraph has no directed cycle of length ≤ 2r.
Otherwise the lifted closed walk would give a further conflict.

The [rank bound](UNIVERSAL_CONFLICTS.md#remove-a-maximal-family-of-short-cycles)
gives acyclic size at most t. It is exactly the statement
`ConflictPacking.rank_cap` in Lean and does not depend on the length
cutoff. Apply (1) with m ≤ n. Then either t ≥ d/2 or t ≥ (d/2)^a
(using acyclic size one on a singleton). Hence for d ≥ 2 we have
at least

    (d/2)^a / (2r)

disjoint conflicts, each on at most 4r labels. In particular, for
every fixed a < 1 one may take r = O_a(log log n).

## Simultaneous separation

Take D = ceil(n/P), p = 1/log₂(2n). For every pair at distance d ≥ D
fix such a packing. Sampling each label independently at rate p misses
all complete conflicts for a given pair with probability at most

    exp(−p^(4r) (D/2)^a / (2r)).

Choose any fixed a strictly between α and 1 and take the least
positive r satisfying (1) with n in place of m. The exponent in
magnitude is n^(a−o(1)), exceeding ln(4L²) for sufficiently large n.
By a union bound and Markov's inequality some sample of size at most
2pn hits all these packings. Exhaustive structural search finds one.
For bounded n take all labels.

Sort once and discard violated candidates. Every conflict contains
a backwards edge, ruling out at least one of the two candidates.
Thus survivors have pairwise distance below D. Predict any survivor
or an arbitrary basis if none survive. When the truth is listed it
survives, so the prediction makes fewer than 2D bit errors. The
repair is always correct even on a miss, with its error-dependent
cost bound.

## A uniform version

Put u = log₂ n and take a = 1 − (log₂ u)/√u for large n.
Since a^r ≤ exp(−(1−a)r), r = O(√u) suffices. The common sample
therefore works for

    log₂ L ≤ n / 2^(C √u log₂ u)

for an absolute sufficiently large C. There is no requirement of
representability. The main unresolved issue is still the cost of
handling menus with log size linear in n.

## Formal scope

[BallGrowth](../../LinearMatroid/BallGrowth.lean) and
[GirthExpansion](../../LinearMatroid/GirthExpansion.lean) prove the
expansion argument for a rational exponent A/B without real
arithmetic. The radius premise is 3^(B^r) m^(A^r) < 4^(B^r),
implied by (1). The graph hypothesis says that opposite radius-r
balls around the same vertex meet only there, as follows from
the exclusion of short cycles. The theorem `powerBound` combines
this with the matroid rank argument. For loop-free residual links
it proves |remaining X|^A ≤ |removed Y|^B under that separation
condition. The packing construction, probabilistic method and
asymptotic bounds above remain written arguments.
