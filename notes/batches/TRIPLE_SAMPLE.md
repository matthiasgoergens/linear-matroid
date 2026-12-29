# Sample the endpoints and keep every middle

[Sampling the middles instead](MIDDLE_PILOT.md) moves the growing factor to a packing requiring marked endpoints on both sides.

A large number of [failed triples](BATCH_COVER.md) can share a few
exceptional predecessors or outsiders. [Trimming](TRIPLE_TRIM.md)
a fixed number from each list can then cost a linear number of
unnecessary deletions. We can remove the trimming error and charge
a slowly growing factor **only on the middle part** of any cover.

There are n weight labels. Give each middle y two public lists Xᵧ,Zᵧ.
The active triples are

    x ∈ Xᵧ, z ∈ Zᵧ, w(x) ≥ w(z).

Count roles separately. Give each physical label distinct endpoint
copies and order the z copy before the x copy on a tie. For the batch
problem y belongs to the proposed basis, Xᵧ is its set of strict
known predecessors and Zᵧ its set of exchangeable outsiders.

**Theorem.** For fixed ε > 0 in expected O_ε(n) comparisons on every
input we can return a valid cover whose expected total size is at most

    (2+ε)(|A| + |K|) + O_ε(L) |B|,                            (1)
    H = 1 + log* (2n),    L = ⌈H log₂(2H)⌉,

for **every** cover A,B,K of the predecessor, middle and outsider
roles respectively. No component of the benchmark is supplied.
The hidden constant is independent of list sizes and overlaps.
There is no additive εn. In particular a sublinear number of
endpoint exceptions and o(n/L) middle exceptions give o(n) output.
There is no claim about total computation time.

## A small linkage matroid

Use an integer d ≥ 4 and p = 1/(dL). Sample the two endpoint shores
independently at rate p per copy, including when they share labels.
Keep all middles. Find a maximal family of active sampled triples
disjoint in each role.

Here is how to do this without sorting. In a directed network make
one source for each sampled z, one vertex for each y and one sink
for each sampled x. Use arcs z → y → x given by the lists. Also
give each x a private source leading directly to its own sink.
The independent sets of sources that can reach distinct sinks on
vertex-disjoint paths form a gammoid. For completeness, split every
vertex into an input and output with a unit-capacity arc. Give a
super-source one unit arc to each available source and connect the
sinks to a super-sink. Subsets of linkable sources remain linkable.
If one independent set is smaller than another, route the smaller
and augment in their union, which admits the larger flow. A simple
augmenting path never returns to the super-source, so it keeps all
previously used source arcs and adds one from the larger set.
Integral paths give augmentation.

The ground set contains **only sampled endpoint copies**. The
private sources give a full basis. Find a minimum basis with
private source prices w(x) and real prices w(z). Route it by any
feasible paths, using no further comparisons.

* Each real path gives an active triple. Otherwise replacing that
  path by the private source at its sink improves the basis.
* No disjoint active triple remains. It could replace the private
  source at its sink by an unused real source through a free middle,
  again improving the basis.

This extends the [private fallback matching](../certificates/STABLE_MATCHING.md)
to a constrained intermediate vertex. The [general solver](../general/FUTURE_TREES.md)
uses expected O(mL) comparisons on m sampled copies. Since E m = 2pn
this costs expected O(n). Empty samples are harmless.

Let J consist of the middles used by these paths. Discard their
endpoints **from the answer**, restoring the full endpoint lists.
On every middle outside J project all active triples onto endpoint
pairs. Run [pivot descent](../certificates/PIVOT_DESCENT.md) with
relative tolerance 1/d on this one bipartite graph. Proposals are
public after J is known. Return its endpoint cover together with J.
These always cover the triples.

## Why the sample transfers

Fix a benchmark. Put e = |A|+|K|, b = |B|, and let s count sampled
copies in A and K. Disjointness gives |J| ≤ s+b. At most s+2b
**unmarked** endpoints occur on the paths. A path outside B uses
at least one marked endpoint, and each path through B can use two
unmarked endpoints.

For T ⊆ B let m(T) be the maximum matching size of the projection
through T **outside A,K**. Let mₛ(T) use just the sampled endpoints
in this same projection. For the random T = B − J,

    mₛ(T) ≤ s + 2b.                                            (2)

Indeed every such sampled edge must meet a used endpoint by
maximality. All its possible witnesses in T are free. The full
projection outside J has cover cost at most e + m(T), by buying
A,K and applying bipartite matching duality to what remains.

The point is to transfer (2) at rate p, although retaining both
ends of a prescribed edge has probability only p². We prove

    E max_{T ⊆ B} [c p m(T) − p b − mₛ(T)]₊ ≤ C_d b,            (3)
    c = (1−1/d)²,    C_d = 2d²(1 + ln(2d+2)).

**Re-pairing.** Fix T before sampling. Fix a maximum matching and
assign each edge to one witnessing middle in T. In each nonempty
group of r edges write the pairs in increasing x order, indexed
from zero. Whenever i ≤ j we also have the active pair xⱼ,zᵢ
through that same middle, since w(zᵢ) ≤ w(xᵢ) ≤ w(xⱼ).
No ordering of the z's is assumed.

In any sampled endpoint cover take k one past the last sampled
uncovered x in the group, or zero if there is none. All sampled
x at indices ≥ k must be paid. So must all sampled z at indices
< k, by the triangular pairs. This reasoning also works if there
are additional edges across groups.

**A short menu.** Take q = ⌈r/d⌉. Round k down to jq with
j ≤ d and jq ≤ k ≤ (j+1)q. The prefix of z before jq and the
suffix of x from (j+1)q still force every sampled member to be
paid. Together they contain at least r−q positions before sampling.
Over all groups we get a set of at least

    (1−1/d)m(T) − b

distinct endpoint copies. The matching was fixed in advance and
each group gives at most d+1 possible sets. Over all subsets of
the **fixed benchmark B**, at most (2d+2)^b candidate sets suffice.
There is no union bound over possible outputs J or benchmark covers.

**Concentration.** A fixed candidate has sampled count N with mean
μ at least p((1−1/d)m(T) − b). Therefore

    (1−1/d) μ ≥ c p m(T) − p b.

If the positive deficit in (3) exceeds u ≥ 0 for some T, applying
the menu to a minimum sampled cover gives a candidate with
N < (1−1/d)μ − u. This requires μ > u. The binomial lower-tail
bound gives probability at most exp(−u/(2d²)) per candidate.
Union bound and integrate the smaller of one and this exponential
times the menu size. This gives (3) for b ≥ 1. For b = 0 the
deficit is zero identically.

**Accounting.** From (2), (3) and E s = pe the expected bill is at most

    pe + b + (1+1/d) [ e + e/c + (2+p+C_d)b/(cp) ].

Choose d sufficiently large as a function of ε. The coefficient
of e tends to two uniformly in L ≥ 1. This proves (1).

## Scope and next question

With any nondecreasing comparison overhead L for solving these
linkage matroids the proof gives the same dependence in (1).
Sorting yields a logarithm. A linear solver for the sampled
linkages would give a constant approximation. More precisely,
only a **maximal** active packing on the sample is needed.

The factor 1/p is real for this particular return rule. Give each
of b middles its own disjoint lists of a = ⌊1/p⌋ endpoints on
both sides, with all pairs active. The best cover pays b. When
p ≤ 1/2, each middle gets an empty sampled left list with probability
(1−p)^a ≥ 1/4. Such a middle is never used, so the projected
endpoint cover pays a there. The expected bill is Ω(b/p).
[Trimming](TRIPLE_TRIM.md) with t = 0 handles these complete
rectangles immediately. A useful next step would be to combine
the two procedures before projecting.

For a basis W this gives a computable upper certificate on misses
after adding D from the [batch theorem](BATCH_COVER.md). It does
not construct a universally good W or prove that D is small.
Existence of a cheap triple cover already suffices for that
theorem's prediction bound without computing a certificate.

[Lean](../../LinearMatroid/TripleSample.lean) checks the triangular
implication, the forced cut and grid rounding, and the count of
unmarked path endpoints. The network argument, concentration and
comparison analysis are written proofs. [Tests](../../scripts/check_triple_sample.py)
exhaust triangular samples through six pairs and check the grouped
lower bound on random projections.
