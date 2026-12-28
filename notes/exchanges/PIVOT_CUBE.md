# One basis change restores many missing exchanges

[Short paths can lose a logarithm](LONG_DETOURS.md). With two true
optima on a binary matroid, imposing any fixed path length loses
Ω(k log k) extra pairs after k exceptions, even for a matching
against disjoint paths.

Compare arbitrary matroids A,B on the same labels. Write D for the
maximum symmetric difference of their greedy answers on a **common**
order. The [joint seed formula](JOINT_SEEDS.md) computes D from
unweighted information. No representation, equal rank or common
basis is required for the first theorem.

## Additive transfer

Take any ordered paired minor of A. In other words, after fixed
contractions there is a list of disjoint pairs, each becoming parallel
nonloops over the preceding pairs. The list may have arbitrary
additional labels interspersed **between** pairs, contracted as we go.
Then **all but at most D of those same pairs, in the same order,
are an ordered paired minor of B**. This holds simultaneously for
all orientations of the retained pairs. In particular on every cut

    |p_A − p_B| ≤ D

for the [paired width](../structure/DELAY_PACKS.md#what-a-cut-measures). The
constant one is sharp. Change m independent parallel pairs to a
direct sum of m/2 free pairs and m/2 pairs of loops, for m even.
The two ranks agree, D = m, and a cut separating every pair has
width m in the first matroid and zero in the second.

D is the maximum total variation of the rank difference along a
maximal chain of subsets. Indeed each disagreement is a unit change.
The [oscillation bound](../structure/DELAY_PACKS.md#stability-under-rank-error)
uses a different parameter, which may be much smaller. For example
if the difference of ranks is monotone then variation equals
oscillation and here we get an additive bound.

### Proof

Scan the contractions first, then the list, then all remaining labels.
In A each pair picks exactly its first member, whichever one comes
first. Whether B has this property at a pair depends only on the set
preceding it. Exchanging the order of earlier pairs has no effect on
this set. For each failing pair choose the orientation exposing at
least one discrepancy. One full order witnesses all failures, so
there are at most D.

In B flip any subset of successful pairs. This swaps just their
selected endpoints and changes no other decisions. Contract **only
the fixed winners** in the initial contractions, failed slices and
interspersed labels. Delete the losers there and the unused suffix.
A failed-slice loser might need an earlier successful pair to span
it, so contracting every discarded label would be unsafe. The
successful choices are independent over the contracted winners for
every orientation. At each successful slice the earlier winners
span the original prefix, so the two endpoints are dependent over
those winners. Adding the later fixed winners preserves dependence,
and independence of the choices keeps both endpoints nonloops.

## The exchanged labels route every missing diagonal

Suppose now that the list is (y_i,x_i) for i = 1 through m with
no gaps, and Y is a basis of B on these labels. Scan y_i before x_i.
Let H be the resulting B basis. Put

    J = {j : x_j belongs to H},   K = {k : y_k is absent from H}.

The two sets have the same size at most D/2, since A picks exactly
Y. Every successful pair exchanges at H. In fact any subset of
successful pairs can be flipped simultaneously, keeping **all**
other bits of H unchanged. So this single small change from Y to H
exposes an entire cube of bases.

Consider any successful i whose exchange was **absent** at Y. In
the original fundamental graph of B at Y there is a path from y_i
to x_i whose internal vertices belong to

    {x_j : j in J, j < i}   and   {y_k : k in K, k > i}.       (1)

In particular both sets supply a neighbour, and the same J,K
work for every successful i. The time restrictions are important.
Allowing all changed labels alone would follow directly from
ordinary basis exchange.

**Proof.** Contract the original basis labels other than y_i and
the later lost y_k in (1). Delete outsiders other than x_i and the
earlier added x_j in (1). This induces exactly the corresponding
subgraph at the surviving original basis. Now contract the earlier
added x_j. The total contracted set is the earlier scan winners
plus the later retained y labels. The earlier winners span the
whole earlier prefix, so before adjoining the later retained labels
the pair is parallel nonloops. Adding them preserves the dependence,
and y_i still wins since all contracted winners and y_i belong to H.
Thus the two are parallel nonloops after the contractions.

If they had been in different components of the induced fundamental
graph, the matroid before the last contractions would split as a
direct sum separating them. Contracting within the summands preserves
this separation, a contradiction. The original diagonal was absent,
so the path has at least three edges.

## A test on arbitrary subsets of bad pairs

Apply the [pair reduction](PAIR_BUDGET.md) when one reversed graph
is a matching. A is the fixing on the matching side, B the other
fixing, Y the common basis on the second shore. Order pairs by
increasing Q(y_i). In A every x_i is supported by y_i and earlier
y's, with y_i essential, by the [triangular argument](TRIANGULAR_TEST.md).
For **any subset I** of bad pairs contract all other y's and delete
all other x's in both matroids. This preserves the triangle in A
and the missing diagonals in B. The two scans differ in at most
2w labels, where w is the common restriction rank minus the number
of pairs before shrinking to I. Indeed the common contractions
can be scanned first and the deletions last. In the full scan both
answers are contained in the restriction answer. Here w ≤ k for
k initial exceptions.

Hence every I admits J,K of size at most w each routing all but
2w pairs by (1). The sets are subsets of I. Every path uses only
edges y_b to x_a with a ≤ i ≤ b, one inequality strict. In particular
all edges are strictly backward in the index order. If we first
select the pairs by red and blue columns as in the pair reduction,
each such edge also satisfies P(y_b) < P(x_a).

This gives a structural test independent of vertex degrees. For
example, suppose for every choice of J,K the number of indices i
with a path (1) is at most c(|J|+|K|). Then at most (2+2c)w pairs
are bad, giving linear matching loss for constant c. One need only
check this on the bad pairs. More generally remove any indices
whose contribution is bounded separately and use the test on the
rest. The test allows paths of arbitrary length but requires them
all to use the same two small sets in the prescribed time ranges.

The restored exchanges are at H. They need not exist at Y. This is
why the theorem alone does not give linear loss in the original
graphs or settle the arbitrary-matroid comparison conjecture.

## Checks

[Lean](../../LinearMatroid/PivotCube.lean) proves the joint orientation
charge, the rank substitution under arbitrary additional labels,
persistence under further contractions retaining y, and the direct
sum contradiction. The translation to minors, the choice of scan
and the graph argument are on paper. Run
`python3 -B scripts/check_pivot_cube.py` for the independent GF(2) check.
It tests every orientation on all binary matrices through dimension
three and 2,000 further matrices through dimension eight, checking
the path restriction in the original graph.
