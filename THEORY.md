# Minimum bases in the comparison model

Let M have n labelled elements E, rank function r, rank R and corank n−R.
Put s = min(R,n−R). Only pairwise comparisons of element weights cost
anything. Even exhaustive preprocessing of the unweighted matroid is free.
Break ties consistently by label and reverse the entire order when needed.
We want the **set** of basis elements. A Las Vegas bound is an expectation
for every fixed input with an always correct answer. No RAM time bound
follows from a comparison bound.

**[General expected comparison bound](notes/general/FUTURE_TREES.md).**
For H = 1 + log* n the written proof gives O(n H log₂(2H)) comparisons
in expectation on every input. Prediction is deterministic and exact
repair uses randomness. Lean verification is partial.

**[Earlier bound](notes/general/CHANNEL_RAMPS.md).** For every
matroid and input order the written argument gives an exact answer in
O(n log₂(2L)) expected comparisons, L = 1 + log₂ n. It uses
[noisy prefix observations](notes/channels/CHANNEL_SPLIT.md) and [adaptive stopping paths](notes/channels/STOPPED_PATHS.md).
Formal verification is partial. This and the [earlier square-root bound](notes/channels/BATCH_VARIANCE.md)
allow expensive structural searches and give no efficient total time guarantee.

[Lazy pivot buffers](notes/pivots/LAZY_PIVOTS.md) give an instance-sensitive
bound for every matroid and at most 4n expected comparisons for
uniform input orders on a fixed matroid.

[Order entropy](notes/entropy/ORDER_ENTROPY.md) gives a deterministic median-pivot
variant with O(n + log(n!) − H) expected comparisons for orders of
entropy H, including uniform orders followed by adversarial edits.

[Local order entropy](notes/entropy/LOCAL_ENTROPY.md) charges interleavings only
on the live labels. Independent uniform orders within k blocks give
O(n + (∑ λ) log k) expected comparisons even with adversarial interleaving.

[Prediction repair](notes/repair/REPAIR_FRONTIER.md) gives expected O(n + k b log₂(2b))
comparisons given any basis missing k winners, without knowing k,
where b = 1 + log₂(1 + log₂ n).

[Ticket replay](notes/repair/TICKET_REPLAY.md) gives a Las Vegas linear
comparison bound if on every input we can predict a membership mask
with at most 17.4% expected wrong bits in expected linear comparisons.

## Greedy facts used throughout

For a strict order and L_x the elements lighter than x, the minimum basis B
contains x precisely when r(L_x + x) > r(L_x). Indeed, greedy has a basis
of every prefix when it finishes that prefix. Thus its selected weights in
increasing order are coordinatewise no larger than those of any basis.
Complementing B gives the maximum basis of the dual. For a candidate
basis F it suffices to check w(b) < w(e) for all b in F, e outside F
with F − b + e a basis. Necessity is by exchange. For sufficiency, the
fundamental circuit of each outside nonloop shows it is spanned by lighter
elements of F. Loops are never chosen.

Write opt(A) for the optimum in the restriction to A. Rejected elements
stay rejected in supersets by monotonicity of closure. In particular

    opt(A ∪ X) = opt(opt(A) ∪ X).

When I ⊆ B and O ⊆ E − B are certified, solve (M/I) ∖ O and adjoin I.
Bases of that minor lift to bases containing I and avoiding O, and the
optimum itself is among them.

## Lower bounds

Every basis can be made uniquely optimal by putting it first. Counting
answers gives log₂(number of bases) as a worst-case lower bound, also for
expected comparisons by the uniform distribution on one order per basis
and the prefix-code bound. This quantity never exceeds n.

**Every successful zero-error computation needs at least n−c comparisons**,
where c is the number of matroid components including singleton loops and
coloops. At a leaf outputting B, orient comparisons from light to heavy.
Each exchangeable b in B and e outside it must have a directed path from
b to e. Otherwise a linear extension could reverse them without changing
the answers. Thus the undirected comparison graph connects at least the
components of the fundamental exchange graph. These are precisely the
matroid components. Each exchange edge belongs to a fundamental circuit,
and each graph component is spanned by its members of B. Its rank is
therefore the number of those members. The component ranks sum to R,
giving a direct sum. Connecting n vertices into at most c components
requires n−c edges. For random trees this argument applies almost surely
since there are finitely many input orders.

Equivalently, the inputs yielding each particular B are the linear extensions
of its height-two exchange order. The decision problem is to locate the
right part of this partition of all permutations using pairwise comparisons.
Cheap verification and few answers alone do not give an identification
algorithm.

## Verification and sampling

[Goddard, Kenyon, King and Schulman](https://epubs.siam.org/doi/10.1137/0222020)
solve set maxima for k keys and m specified nonempty sets using
O(k log(2+m/k)) expected comparisons, also capped by sorting.
See [Theorem 3.3 in the authors’ PDF](https://people.computing.clemson.edu/~goddard/papers/siamese.pdf#page=11).
Their t-maxima upper bound for m ≥ 2k and t ≥ 16 is
O(k log(mt/k)). Fix t = 16, retaining just the maximum. Pad
the family to at least 2k by repeating requests if needed (empty
families and universes of at most one key need no comparisons).
This avoids reading the shorthand logarithm in the all-m corollary
literally when m is small. The expectation is over the algorithm’s
coins on a fixed order.
See [Pettie and Ramachandran, §1 and §6](https://web.eecs.umich.edu/~pettie/papers/random-mst.pdf).
For a candidate independent F, compute the maximum of the members of F in
each fundamental circuit of e outside F spanned by F. Ignore loops and
handle elements outside the span separately. Compare the maxima with e.
This finds every e spanned by strictly lighter elements of F in expected
O(n) comparisons. For F a basis it verifies optimality and identifies a
best exchange per outside nonloop. Reverse order and dualise for replacements
of inside elements. Even binary representations [I | A] realise arbitrary
set systems as supports of fundamental circuits with the outside item removed.

[What failed verifications reveal](notes/lower-bounds/VERIFY_ORACLE.md) gives a sharp
restriction on using these reports alone. On U(r,2r), classifying k
labels takes exactly ceil(k/2) deterministic reports in the worst case,
even with adaptive candidates and both best-partner lists.

**Karger's sampling lemma.** Sample elements independently with probability
p and solve the sampled restriction to obtain F. Keep all elements not
spanned by strictly lighter members of F, including F itself. No optimum
element is lost. In increasing order an element is kept precisely when
it is outside the span of previous sampled elements. That event is
determined before its own coin. Each kept element joins F with conditional
probability p, so p E[kept] = E[|F|] ≤ R. Moreover the number kept is
dominated by the number of independent trials to R successes. This also
bounds the sorting cost of the survivors for p = 1/2 by O(R log(R+1))
in expectation, by the exponential upper tail beyond 4R trials.

[The exact filtering law](notes/sampling/FILTER_LAW.md) gives the entire distribution
of Karger rejection counts from the rank-size table, even conditional
on sample rank and size. A uniform basis needs no recursive solve.

[Two-sided filtering](notes/sampling/SAMPLE_CUT.md) leaves exactly E[λ(S)]/p
labels undecided in expectation, independent of weight order. At half
sampling the worst expected number classified is Θ(√n), attained
on balanced uniform matroids.

[Karger's thesis, §§11.2.2–3](https://people.csail.mit.edu/karger/Papers/thesis.pdf#page=200)
gives the recursive refinement and its scheduling application. Dualise
so the initial rank is s. Return immediately for s = 0. While the current
size exceeds 4s, recursively solve a half-sample, filter as above and
**sort** the kept set for greedy. Sort directly at the base case. Use
the same original s as a rank upper bound throughout. The expected sum of
sample sizes is ≤ 2n, and the expected number of levels is
O(1+log(n/s)), by summing min(1,n/(4s · 2^i)) for the probabilities of
continuing. This gives the comparison bound

    O(n + s log(s+1) log(n/s)).

It is linear for s = O(n/(log n log log n)), in particular for
s = O(n^{1−δ}) with fixed δ > 0. It gives no improvement over sorting
when s = n/2. Recursing on the kept set instead runs into the same
obstacle, since 2s may be n. In graphs Borůvka contractions reduce rank.

## Two deterministic reductions

**Balanced size.** Assume 0 < R ≤ n/2 by duality. Start with a basis,
then merge in batches of R elements by solving the restriction to the
retained basis plus the next batch. Pad the last batch with previously
discarded elements if necessary. Composability proves correctness.
There are ⌈(n−R)/R⌉ calls of size 2R and rank R. Sorting per call gives
O(n log(s+1)) deterministic comparisons. A linear solver for balanced
instances gives a linear solver for all instances.

**Two disjoint bases.** In fact this extra promise suffices. First, if
a ground set splits into two independent sets, extend each to a basis
using fresh parallel copies of original elements. Make all copies heavier
than all originals, ordering copies by label. The original ground spans,
so none is selected. This costs no unknown comparisons. Use reversed
sentinels for maximisation.

Choose A maximising |A| − 2r(A). Write a = r(A). For X outside A,

    |X| ≤ 2(r(A ∪ X) − a).

For X inside A, comparison with A − X gives

    |X| ≥ 2(a − r(A − X)),
    hence |X| ≤ 2 r_{(M|A)*}(X).

By [Edmonds' matroid partition theorem](https://sites.math.washington.edu/~thomas/teaching/m514_web/50YearsIP.pdf#page=224),
both M/A and (M|A)* split into two independent sets. Compute opt(A)
by solving the latter in reverse order. Discard A − opt(A). Split E − A
as above and add opt(A) to either side. This is still a partition into
independent sets in the remaining restriction since opt(A) spans A.
Solve that restriction. By composability the answer is global. Total
padded size is 2(|A|−a) + 2R ≤ 2n since R−a ≤ |E−A|.
Zero-rank calls are free. This reduction is for all matroids. A restricted
class may fail to be closed under the parallel extensions used here.

## Further linear cases and stability

* Uniform and partition matroids admit deterministic linear selection.
  Direct sums of linear instances with a uniform constant do too.
* A paving matroid of rank R > 0 has no circuit smaller than R. Select the
  first R−1 elements, then find the lightest feasible completion by a scan.
  Dualise for dual paving. In general the first g−1 elements are safe for
  girth g, and the last g*−1 are rejectable for cogirth g*. Treat free or
  zero-rank pieces separately.
* If every remaining nontrivial minor has linearly many disjoint circuits
  or linearly many disjoint cocircuits, discard their maxima or contract
  their minima, respectively. Selection in disjoint sets costs at most
  the current size. The sizes decrease geometrically. The alternatives
  can vary by round.
* Graphic and cographic matroids admit deterministic linear comparisons
  by [Khanna, Putterman and Song](https://arxiv.org/abs/2611.31187).
  For the randomised approach see [Karger, Klein and Tarjan](https://doi.org/10.1145/201019.201022).
* If deleting k known elements gives an easy instance, solve it, retain
  its optimum and restore the k elements. The remaining corank is ≤ k.
  Apply the sampling bound, or dualise for contraction. For a uniform
  upper bound with 1 ≤ k ≤ n/2 use O(n+k log(k+1) log(n/k)), since
  s log(n/s) = O(k log(n/k)) for s ≤ k. A mixed deletion/contraction
  distance works by restoring the two batches in reverse order.
* [Heap evaluation](notes/heaps/HEAPS.md) gives another deterministic linear case.
  Laminar capacities generalise a chain to a tree. One can merge child
  survivor sets and truncate at each parent. A reverse pass on this tree is unnecessary.
  [One-sided certification and sampling](notes/heaps/UPPER.md) give expected linear
  comparisons for all laminar matroids and their duals.

## A possible incremental formulation

For a presentation order independent of weights let F_i be the unpresented
suffix. Then M_i = M/F_i on the presented elements has rank jumps 0 or 1.
Optima are nested. In moving backwards contract the latest element x.
For a nonloop, force x to the front of the greedy order. This can only
cause other chosen elements to drop, by diminishing returns. Remove x
from the result to obtain the contraction optimum. For a loop nothing
changes. Thus a monotone chain exists for *every* order. Efficient
maintenance for even one order is a different question. A promising
presentation must come with a proof that every matroid has one, or with
a characterisation of the class it covers.

[Partial two-basis reduction](notes/projections/PARTIAL_STEP.md) shows that certifying a
constant fraction of the winners on two supplied bases also suffices.

[Provisional projections](notes/structure/PROJECTION.md) give a rank-only lifting test
for rejection certificates, inspired by the deterministic MST algorithm.
