# Selection in hidden blocks with outliers

[A sorted sample](FLAG_SAMPLE.md) allows hidden blocks of varying sizes and nondecreasing quota fractions. A total defect of n^(1−ε) suffices for exact expected linear comparisons.

[Two candidate partners](PIVOT_CHAINS.md) handle adjacent pivotal
pairs. Here the hidden groups can be arbitrarily large. We need
only compare extrema of intersecting candidate groups and run
ordinary selection inside them. The matroid can have dependencies
between groups. We also allow imperfect uniform slices.

## The promise and the bound

Take a matroid on n labels, unknown strict cheap-first order and
free structural computation. Fix a public block size g and quota a
with 0 < a < g. The order can be cut into consecutive blocks of
size g and singletons. Their positions and contents are hidden.
For a block X, contract all earlier labels and restrict to X. Write
r_X for the resulting rank function. Charge the block

    e(X) = r_X(X) + a − 2 min_{S ⊆ X, |S|=a} r_X(S).

This is exactly the worst number of membership mistakes in choosing
the cheapest a labels of X instead of its greedy basis, over internal
orders. Indeed the first a labels contain exactly their rank in
winners. Zero charge means a uniform slice of rank a. Count each
singleton as one unit. Suppose the sum of all charges is at most h.
The costs depend on the order through the slices and the cuts.

**Result.** For each fixed ε > 0, if h ≤ n^(1/6−ε), exact minimum
basis takes expected O_ε(n) comparisons on every promised order.
The constant is independent of g and a. With bounded g one can
replace 1/6 by 1/5. The algorithm can use the promised upper bound
without knowing the actual cost. There is no requirement on
recursive minors.

More precisely let b = g−a, ρ = min(a,b)/g and
T = max(1,ceil(3h/ρ)). A deterministic O(n)-comparison procedure
predicts a membership mask with Hamming error

    O(min(n, T² + √(ng T⁵), n T/g + h, ρ n + h)).             (1)

For h = 0 the blocks are fixed as unordered sets and selection alone
is exact, as in [recovery by density](BLOCK_TRAILS.md#recovering-hidden-uniform-blocks-for-free).
For h > 0 we give the proof below. The parameters g,a,h are supplied
to the predictor. If no order meeting the bound survives the
comparisons, return any mask. Exact repair remains valid even then,
with no promise of the improved cost.

## 1. Interleave two scans

Take two candidate descriptions P,Q, each an order and its cut.
Read their blocks and singletons in **any** interleaving that
preserves the two individual sequences. Let U be the union of
the processed prefixes and track

    g r(U) − a |U|.

For a size-g block X with s labels already in U, adding the remaining
labels raises rank by at most

    r_X(X) − r_X(X ∩ U) ≤ max(0,a−s) + e(X).

The first inequality is diminishing returns since U includes the
block's own preceding prefix. For the second, let m be the minimum
rank of an a-subset. Extending or trimming X ∩ U to size a shows
m ≤ r_X(X ∩ U) + max(0,a−s), and r_X(X)−m ≤ e(X).

Consequently the potential increases by at most

    g e(X) − min(a,b) min(s,g−s).

For s ≤ a the deduction before weakening is bs and for s ≥ a it
is a(g−s). A singleton increases the potential by at most g.
The final potential is at least −gh by summing over one description,
since |r_X(X)−a| ≤ e(X). Thus in every interleaving

    Σ min(s,g−s) ≤ T,                                         (2)

summing over all full blocks on both sides. This one inequality
will pay for the search for blocks and for the final decoding.

### Two positions for a cut

Mark distinct size-g blocks X of Q in order. For each choose an
intersecting, different size-g block A in P. Allow the A indices
to repeat, requiring only that they be nondecreasing. Write c for
the intersection size, and u,v for the numbers of X labels strictly
before and after A in P.

In one sweep process each marked X just before A, in another just
after A. Both schedules exist by monotonicity, even at repeated
indices. Earlier Q blocks contain no label of X. Thus s equals u
in the first and u+c in the second. Since

    min(c,g−c) ≤ min(u,c+v) + min(u+c,v),

summing gives

    Σ min(c,g−c) ≤ 2T.                                        (3)

In particular there are at most 2T marked blocks. The allowance for
repeated A indices matters when marking one label from each X.

### Three descriptions

Take P,Q,R. At most D = (2T)³ **blocks** X of R contain a label
whose blocks in all three are defined, full size and pairwise
different. Choose one witness per such X and order them by X.
Write p,q for the P,Q block indices of each witness. Give each
witness three coordinates.

1. Length of a longest subsequence ending there in R order with
   nondecreasing p.
2. The same with q.
3. Length of a longest chain ending there with both p and q
   strictly increasing, irrespective of R order.

All coordinates lie between 1 and 2T by (3). If two witnesses in
R order have the same first two coordinates, both p and q must
strictly decrease, so the third coordinates differ. This proves
the bound without charging once per label inside X.

## 2. Two disjoint families of candidates

Take all full blocks of any one public description P. In a second
family collect disjoint full blocks by the following procedure.
Let N = floor(n/g). At each of t rounds choose a public description
offering the most full blocks that are absent from the first family,
avoid the singletons of P and are disjoint from the second family
so far. Add all these offers. Unweighted searches may be exponential.

In any actual description R at most

    B = h + tD + N/t

full blocks are missing from the union. At most h hit the singletons
of P. The remaining eligible maximum is at most N/t since it only
decreases and the second family has at most N blocks. A missing
block excluded by a collision with a round's offer contains a
witness for the three descriptions P, that round and R. Indeed
neither the offer nor the missing block is a P block, and they
are different. This costs at most D blocks per round.

If D ≤ N use t = ceil(√(N/D)), giving B = O(h + √(ND)).
If D > N simply use the trivial error n for the second term in
(1), which already bounds n up to a constant.

## 3. Resolve the ambiguity using extrema

Find both extrema and the cheapest a labels of every candidate
block. For each intersecting pair of distinct candidates compare
their four extrema against each other. There are at most n such
pairs because the two families are separately disjoint. All of
this costs O(n) deterministic comparisons by linear selection.

Choose any compatible description Q and predict by local selection
on Q. Compare it with the true description R. First replace both
greedy answers by local selections, taking no singleton. This
costs at most 2h bits. On each side at most m = h + gB labels are
outside retained full blocks, where retained means present in the
public union. Ignore these labels on both sides at cost at most 2m.
Shared retained blocks have identical decisions.

Make a bipartite graph of the remaining retained Q and R blocks,
with an edge for each nonempty intersection. Every such pair X,Y
consists of different sets of equal size. Their weight intervals
overlap and neither interval can contain the other. Indeed if
both Y extrema were inside the X interval, then in the description
where X is consecutive it would contain all of Y. This is impossible,
and all the extrema comparisons agree in the two orders. Equal
endpoints on the touching sides of intervals are allowed.

Orient each edge by increasing minimum. On X → Y, the minimum of
Y belongs to X, since X is consecutive in its own description.
Likewise the maximum of X belongs to Y. Each vertex therefore
has at most one predecessor and one successor, and there is no
cycle. The components are directed paths.

Each path with edges has an endpoint block containing at least
one label outside the opposite retained blocks. Otherwise it would
be covered by its unique neighbour of equal size. There are at most
2m such paths. On each path alternate edges form two lists of
intersections to which (3) applies. Indeed the Q blocks and R
blocks each occur in increasing order along the path, by the
comparisons of minima and their contiguity in the corresponding
description.

On an intersection of size c, the two selected sets restrict to
nested prefixes in the true order, since selection in both blocks
was done by comparison. The prefix lengths are between
max(0,a−(g−c)) and min(a,c). Hence they differ by at most
min(c,g−c). Each path costs at most 4T errors by (3). Total
error is O(Tm), giving the second term of (1).

## 4. Very large and very sparse blocks

When g > 4T, take any one public description P and just select
inside its blocks. For each P block X, every prefix of complete
steps of the true description R cuts X with at most T labels on
the smaller side, by (2). To see this, process the R prefix and
then the P steps through X. The step taking the count past half
must therefore be a full R block Y with |X ∩ Y| ≥ g−2T. These
partners are distinct. On the intersection selection differs in
at most 2T bits by the prefix argument, and there are at most
2T other labels per X plus the P singletons. Including local
selection errors gives O(nT/g + h). For g ≤ 4T this bound follows
from the trivial mask. Finally guessing the minority status absent
everywhere costs at most ρn + h by the rank estimate.

## 5. From the mask to exact optimisation

The minimum of √(ng T⁵) and nT/g is at most n^(2/3) T²,
by taking their weighted geometric mean with weights 2/3 and 1/3.
If h ≤ n^(1/6−ε), either ρ ≤ n^(−ε/2) and the minority bound is
polynomially sublinear, or T = O(n^(1/6−ε/2)) and the combined
bound is polynomially sublinear. For bounded g use ρ ≥ 1/g and
the second term of (1) directly. [Single-mask repair](../repair/SAMPLE_POTENTIAL.md)
then gives exact expected linear comparisons, including on the
intermediate problems it creates. Repair is always correct.

[Lean](../../LinearMatroid/UniformSweep.lean) checks the arithmetic of
the uniform defect, the sweep potential and total charge, the two
cuts, separation of the three coordinates, interval crossing and
the selection overlap bound. The constructions and application of
repair are written proofs. The restriction that all regular blocks
have the same size is used in the crossing and endpoint arguments.
The theorem does not give a small h on every matroid order.
