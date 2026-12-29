# Contract an outsider or keep it in the smaller problem?

[Rank bands](RANK_BAND.md) use a price cutoff to locate a prefix of
winning rows. Here we allow **arbitrary scattered rows** and seek
progress on the original matroid. There is no uniformity, ordering
or projection-agreement promise. The quantity we compete with is
the best margin of a family of smaller problems, even if chosen
after seeing every weight.

Suppose an outsider could interfere with a row we hope to certify.
Contracting it in the local test may cost one unit of rank. Keeping
it in the test costs one label but leaves the rank intact. Many
outsiders together may cost very little rank. The following algorithm
preserves this choice even after we have decided which labels to use
elsewhere.

## The benchmark

Minimise with a strict order on n labels. Prepare any collection of
pairs (B,G) with B a basis and G a nonempty subset of B. Even the
bases can differ. Put V = Σ |G|, counting overlaps.

In each group we may skip or make one request as follows.

* Choose any nonempty S ⊆ G. Let X be all outsiders (labels outside
  B) cheaper than the dearest member of S.
* Keep any Y ⊆ X. Contract (B − S) ∪ (X − Y) and restrict to S ∪ Y.
  The supports S ∪ Y must be disjoint across requests. Contracted
  sets have no such restriction.

Write R_S for rank in M/(B − S). This local problem has size
u = |S| + |Y| and rank w = |S| − R_S(X − Y), since the rows complete
the contractions to a spanning set. Its majority margin is

    2w − u = |S| − 2 R_S(X − Y) − |Y|.                       (1)

Every local winner is a true winner. Indeed every cheaper predecessor
is present or contracted at its test. Thus a direct sum of the local
problems qualifies for the [auxiliary majority reduction](../pivots/IDEAL_CORE.md).
We need only specify these problems, without solving them.

**Theorem.** Let OPT maximise the sum of (1) subject to disjointness.
For any positive integer t one can construct an auxiliary problem
with all winners correct and margin at least

    OPT − V/t

using expected O(n log₂(2+tV/n)) comparisons on every order, plus
preparation. The output guarantee holds on every run. Unweighted
search may be exponential. In particular for V = O(n) and fixed
accuracy this costs expected linear comparisons.

This would give the general linear bound if, in the smaller-rank
orientation of IDEAL_CORE and its indicated rank range, we could
prepare groups of total size O(n) with expected OPT at least a fixed
positive fraction of n in expected linear comparisons. That step
is open. The algorithm can also be used in the reversed dual with
the corresponding interpretation of its certificates.

## One report for every decision about the rows

First fix one price threshold in G. Let X be the outsiders below
it. Permit any S among group rows at or below the threshold. Using
a later threshold than the last retained row is safe. Put R = R_G.
On outsider subsets A use the capped function

    f(A) = min_{T ⊆ A} 2 R(T) + |A − T|.

This is the rank of the union of two copies of the projection, but
we need only submodularity. Take minimisers on two sets and use
their union and intersection as trials. The rank terms satisfy
submodularity and the cardinality terms sum exactly. Monotonicity
follows by intersecting a minimiser with the smaller domain.
Also f is normalised, integer valued and at most 2|G|.

Obtain **any** H ⊆ X with f(H) = f(X). Find the greatest minimiser
Z on H, which exists by closure under unions. Then

    R(Z ∪ (X − H)) = R(Z).                                   (2)

Indeed for a minimiser T on X, intersect with H. Neither term in
the formula can increase, so both are unchanged. Thus X − H ⊆ T,
R(H ∩ T) = R(T) and H ∩ T ⊆ Z. This proves (2).

Here is the key simultaneous equality. For *every* S as above and
*every* permission set L of labels still available to keep,

    min_{Y ⊆ X ∩ L}   2 R_S(X − Y) + |Y|
      = min_{Y ⊆ (H − Z) ∩ L}   2 R_S(H − Y) + |Y|.           (3)

For the easy direction, every right-hand choice contracts Z, hence
spans all missing outsiders by (2), even after the extra contraction
G − S. We can actually build the minor using H − Y in place of X − Y.
All greedy tests on S ∪ Y are unchanged, by diminishing returns.

Conversely, start with any left-hand choice and write T = X − Y.
Move all of Z to the contracted side. The extra rank costs at most

    2 [R_S(T ∪ Z) − R_S(T)]
        ≤ 2 [R(Z) − R(T ∩ Z)] ≤ |Z − T|.

The first inequality drops contractions. The second compares Z with
T ∩ Z in the minimisation on H. Exactly |Z − T| labels cease to be
paid for. All still retained labels outside H can now be contracted
for free by (2). Thus we preserve or improve the score while only
**shrinking** the kept set. This last property allows simultaneous
optimisation with conflicts, without knowing the permission sets
when making the report.

An ordinary rank span would not suffice. With one row and two earlier
parallel outsiders all three parallel, keeping a lone representative
appears to cost one, but keeping just one of the two outsiders still
leaves the other to contract. The true minimum cost is two. The
capped function forces both to be reported here.

## Finding the thresholds

Divide each G into consecutive chunks of size ⌈|G|/t⌉, except
possibly the last. Take the last row of each chunk as a threshold.
For any benchmark S round its last row **down** to the previous
threshold if needed. Drop the selected rows beyond the rounded
threshold. Fewer than |G|/t rows disappear. If none remain, skipping
loses at most that many margin units.

Otherwise keep only the previously paid outsiders below the new
threshold. The remaining contracted outsiders are a subset of the
old ones, and forcing the dropped rows only decreases their
conditional rank. Therefore (1) falls by at most the number of
dropped rows. Disjointness persists. The rounded requests need
not use a threshold that is itself a retained row.

Chunk boundaries and their maxima cost O(V log₂(2+t)) comparisons
when V ≤ n. For general V use the [marked cutoff algorithm](../batches/MARKED_CUTOFF.md)
on at most t copies of each group, marking every element and asking
for the corresponding prefix lengths by counting predecessors.
This gives the stated logarithmic bound even for overlapping lists.
One shared extrema batch finds the last rows of those prefixes.

For each threshold y make a copy of f on cells (x,y) for outside
keys x. Sum the functions, even when copies use the same cells.
The total rank bound is 2tV. One [active comparison span](../batches/CELL_SPAN.md)
therefore returns all the required reports within the same expected
cost. Equality for the sum implies equality in each copy. Compute Z
and optimise the right-hand choices in (3) jointly by unweighted
search. The rounded optimum can only improve under compression.
This proves the theorem.

## What this handles and what it misses

With no paid outsiders this searches for a large set of rows whose
earlier outsiders have small rank *after the unwanted rows have been
contracted*. With all outsiders paid it tolerates independent
competitors. For example in a rank-g uniform matroid with g rows
and h < g outsiders all arriving before the rows, keeping them
gives margin g−h while contracting them gives g−2h. With many
parallel copies of a single outsider the rank bill is at most two.
The choice need not be global, and overlaps may force different
choices in different groups.

The test conservatively admits every outsider below a common price
even if it cannot beat the particular row it can replace. For a
limitation, take g disjoint parallel pairs with order
b₁,x₁,b₂,x₂,…,b_g,x_g, rows bᵢ. All rows win. In one group, for
any S ending at bⱼ, each selected row except the last has its own
parallel outsider in X. It costs at least one to handle each of
these independent threats, so OPT is just one. Singleton groups
give margin g. This illustrates why preparing groups matters.
The [improving path approach](../rivals/IMPROVING_PATHS.md) instead
uses individual comparisons and can ignore some neighbours.

[OutsiderSpan.lean](../../LinearMatroid/OutsiderSpan.lean) checks
restriction of a minimiser, coverage of the missing labels, the
cost of moving the core under additional contractions and the
lifting rank test. The submodular batching, existence of the
greatest minimiser, rounding and assembly are written arguments.
[check_outsider_span.py](../../scripts/check_outsider_span.py)
checks all matroids, bases and orders through four labels, all
groups and row thresholds, all 27,187 spanning reports and 167,778
choices of retained rows and permission sets. It also checks local
winner lifting.

[Charging only improving exchanges](EXCHANGE_SPAN.md) fixes the
parallel-pair example and permits different exceptions per outsider.
