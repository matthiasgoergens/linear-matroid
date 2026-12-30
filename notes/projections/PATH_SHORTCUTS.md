# Sharing a path without learning the cost of every branch

[Omitting swaps](MERGE_BARRIER.md) can require sorting even when one proposal needs no movement. [Price buckets](PRICE_BUCKETS.md) remove the graph-size charge for shared shortcuts with few distinct disabled prices.

An [augmenting path](AUGMENT_MERGE.md) proposes many swaps in parallel.
We can sometimes skip a whole interval with a single comparison.
The following results minimise the number of swap positions left
available, within this shortcut rule.

* One path of m positions takes at most 4m comparisons.
* For paths sharing a common initial segment followed by an arbitrary
  directed acyclic graph of continuations, we can minimise the number
  of positions enabled in the common segment **jointly**, in linear
  comparisons in the graph size. Any subset of continuation positions
  may already be enabled. The graph can describe exponentially many paths.
* Reporting the separate minima can require Ω(n log n) comparisons on
  n labels even for a common path with single-step branches and a matroid
  consisting of parallel pairs.

These are costs for preparing [a correction](EXCHANGE_SCREEN.md).
We still have to solve the resulting minor. Throughout, prices are
strict and smaller is better.

## The rule and its matroid interpretation

Write (xᵢ,yᵢ) for the unit edges in order on a shortest augmentation,
challenger first. Partition these positions into tiles.

* Pay for one enabled position and swap in xᵢ.
* Skip any interval [i,j], including a singleton, if yⱼ < xᵢ.

In the second case replace the entire intervening alternating subpath
by the free forward edge from xᵢ to yⱼ. This edge was not in the
original free matching, since the path is simple and has its matched
edges going backwards. The compressed path still augments.
A paid singleton with yᵢ < xᵢ can always be skipped instead, so only
improving swaps need be made. Triangularity of the original path makes
every subset feasible. The same ticket argument as for the original
augmentation now gives domination of D and of the proposal up to its
tolerance. Only the unit edges are used as shortcut endpoints here.

For a menu at a common D, each path can use a different tiling.
Mark **both ends** of all enabled positions. Each separate answer
respects the same freezes outside the marks. Optimising once on the
marked minor thus meets all their guarantees. No tilings have to be
reported. Minimising positions controls marks by twice that number,
with possible further savings from shared labels. This also works for
any family with the stated path certificates, independently of how
the paths were found. It does not give such certificates for arbitrary
large changes of forecast.

## A linear scan, even when a late shortcut undoes a long run

Use indices starting at zero. Let dⱼ be the minimum number of paid
positions before j, with all positions enabled. Start d₀ = 0. By the
last tile,

    dⱼ₊₁ = min( dⱼ+1, min{ dᵢ : i ≤ j and yⱼ < xᵢ } ).

For each level b store the dearest xᵢ seen at cost dᵢ = b, and cache
the dearest among levels through b. At j insert xⱼ at b = dⱼ and
refresh just that cumulative maximum using the one at b−1. All lower
caches are current. This holds initially, and the next level is at
most b+1, so no stale higher entry is used before being refreshed.

Compare yⱼ with the cumulative maximum at b, then at b−1 and so on
while the maximum is dearer than yⱼ.
Return one plus the first failing level, treating −1 as failing.
Save the successful witness at the lowest successful level, or pay
if none succeeded. The number of probes is at most dⱼ+2−dⱼ₊₁.
Summing gives at most 2m probes plus at most 2m comparisons to
maintain the maxima. Backtrack once for an optimal tiling.

There is an additional guarantee. Among retained paid steps i ≤ j
we have xᵢ < yⱼ, since otherwise we could skip the interval and
save at least one. Contract the rows of D outside the retained steps
and restrict to retained pairs. Each initial segment of challengers
spans the corresponding rows, by triangularity and independence.
Thus each retained yⱼ is spanned by cheaper retained challengers.
The retained challengers are **the exact local optimum**. In a real
matroid this permits either [one-sided completion](../exchanges/PROFILE_BUDGET.md)
to certify as many global decisions as there are retained steps.
The completion is a separate cost. This argument is for a shortest
tiling of one unrestricted path.

## Two prices summarise all continuations

Fix the enabled positions in the tails. We choose a minimum cardinality
subset of the common initial segment (the trunk) to enable so that
every path is tileable. A tail starts immediately after the trunk.
First suppose every tail is nonempty. For each tail p define

* e(p) to say the tail can be tiled from its start,
* t(p) to be the cheapest row y in the tail after which the rest
  can be tiled. At least the last row qualifies.

A shortcut starting in the trunk with challenger x can finish the
problem on p exactly when x > t(p). Store just two maxima,

    A = max{ t(p) : e(p) false },    B = max{ t(p) : all p },

using bottom for an empty maximum. Merge alternatives by taking
componentwise maxima. At a last node (x,y) the values are B = y
and A = bottom if enabled or x > y, otherwise A = y.

Prepend a node (x,y) to a nonempty family of nonempty tails. The
new prices are

    B' = max(A, min(y,B))
    u  = A if enabled, B' otherwise
    A' = u if u > x, bottom otherwise.

Indeed a tail which was tileable now allows y as an extra landing,
while every other tail keeps its old threshold. Taking the maximum
gives B' (a tail achieving B either keeps B or contributes min(y,B)).
Paying can rescue exactly the previously tileable tails when enabled.
Of the remaining candidates only thresholds above x survive, so the
maximum suffices. Comparisons here are between a row and a challenger
on the same path, hence strict. Process the DAG backwards in linear
comparisons in vertices plus arcs. Termination at an internal node
can be treated as an extra last-node alternative.

## The splice

For any fixed set of enabled trunk positions, let X be the dearest
challenger at a trunk position **reachable** by tiling the part
strictly before it, or bottom if none. Let F say the full trunk is
tileable. A tail can either use F and start normally, or cross from
some reachable position. Therefore all paths work exactly when

    X > B    or    (F and (A is bottom or X > A)).               (1)

An additional empty tail simply requires F, leaving only the second
case. With no nonempty tails just tile the trunk.

The first alternative costs the minimum dᵢ with xᵢ > B. If A is
bottom, the second costs dₘ for trunk length m. Otherwise the second
costs exactly the cheapest **single** full tiling visiting a boundary
i with xᵢ > A before step i.

To prove this, take the first reachable such i under any feasible
enabled set for that alternative. Choose a full tiling. If it misses
the boundary, a shortcut [l,j] straddles it, l < i ≤ j. Since l was
reachable, xₗ ≤ A. Thus yⱼ < xₗ ≤ A < xᵢ. Take a route to i, skip
[i,j] and keep the rest of the full tiling. This uses only enabled
positions. Conversely one such tiling witnesses both requirements.

Compute that constrained minimum by a second scan. Start with no
finite cost. At each i with xᵢ > A allow a fresh entry at cost dᵢ
before the insertion, taking the lesser of this and the running
cost. This computes minimum paths with a designated visit by the
same last-tile recurrence. Reconstruct the ordinary prefix up to the
chosen entry and append the constrained suffix. Skip infinite levels
before the first entry. The first finite cost is at most m, later
entries can only decrease the running cost, and the cache argument
still applies with missing levels empty. The total stays linear.
Choose the cheaper feasible alternative in (1), or report impossibility.

## Why separate answers are too much information

Take m parallel pairs (xᵢ,dᵢ) and m further pairs (vⱼ,zⱼ), with D
taking all d and z. Proposal j switches all first pairs and pair j
of the second group. Publicly know only dᵢ < xᵢ₊₁ for i < m and
dₘ < vⱼ for every j (indices here start at one). These give the
backwards matching for a unique augmenting path through all first
pairs then pair j. The only exchanges are diagonal. The public
matching shortfall is one.

Consider actual orders with

    x₁ < d₁ < x₂ < d₂ < … < xₘ < dₘ < all vⱼ,

placing each zⱼ independently in any of the m+1 gaps relative to
the x's, before all v's. No trunk interval can be skipped internally.
The terminal step is free. With it enabled or disabled the minimum
number of paid trunk positions for path j is exactly the number of
xᵢ cheaper than zⱼ. Indeed the earliest possible shortcut to the last
row starts at the first xᵢ dearer than zⱼ.

The vector has (m+1)^m possible values. The binary decision tree
bound, or uniform averaging for Las Vegas algorithms, gives the
claimed lower bound. The common optimum on these orders needs only
the largest of those counts, and taking all cheaper pair endpoints
solves the entire matroid in 2m comparisons. The obstruction concerns
the separate costs alone.

## Checks and scope

[Lean](../../LinearMatroid/PathShortcuts.lean) proves minimum path
cost and the telescoping probe bound for the single scan assuming
correct threshold probes. It also proves the splice for a first reachable
challenger above threshold, the singleton price recurrence, and that
prepending distributes over merging alternatives. The cache implementation,
integration of the two scans, DAG traversal and matroid application are
written proofs. The [price implementation](../../scripts/check_path_shortcuts.py)
checks 41,067 orders up to four steps against the quadratic recurrence.
The [shared implementation](../../scripts/check_shared_shortcuts.py)
checks both summaries and exact optimum against enumeration on 12,000
seeded instances. The shared result charges the graph size. A dense
graph on few labels can still cost too much. Also, for one-unit gains
alone [prefix repair](../repair/PREFIX_REPAIR.md) already gives the
required domination. The additional information here is where we
can confine the changes.
