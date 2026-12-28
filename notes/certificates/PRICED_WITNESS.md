# Charging witnesses without finding the first pivot

[Prescribed greedy matching](ORDERED_MATCHING.md) recovers disjoint
exchanges in any public priority order. Decreasing prices give a
factor-two approximation at every cardinality budget. The required
order can itself encode sorting.

Suppose we want a cheap witness for every row reported by a
[random greedy cover](PIVOT_COVER.md). The first pivot to retire a
row gives a useful accounting identity. We can exploit that identity
even when we never find the first pivot.

Use n vertices in a public bipartite graph. An edge is active when
its key is cheaper than its row. Give each edge a **public** price
c(e) ≥ 0, independent of the hidden order. Let M be the maximum
total price of a matching of active edges. Only comparisons of the
hidden weights count. Use fixed tie breaks.

**Theorem.** For any fixed ε > 0, in expected O_ε(n) comparisons
on every order we can produce the uniform random greedy cover and
one active edge to a kept key for **every victim row**, satisfying

    E total price of the reported edges ≤ (1+ε) M.

The same algorithm can return an always valid upper bound U on M
with E U ≤ 34 M, and vertex charges of total U covering every active
edge price. There is no dependence on the size or range of the
prices. All estimates and reports use only the hidden comparisons,
the public data and independent coins.

For example take the improving exchanges of any reference basis.
Give each label a penalty for predicting its membership incorrectly,
and charge each exchange the sum of its endpoint penalties. The
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
pairs all mistakes along improving edges. So U certifies an upper
bound on their total penalty without solving the matroid. M can be
larger than the penalty of the actual mistakes. We obtain no matching
of weight comparable to M.

## 1. Many covers, one charge for the ground set

For any finite family of proposal graphs on the same n vertices,
write τᵢ for minimum vertex cover size of the active edges of graph i.
Compute the random greedy covers of all graphs using the **same**
uniform permutation. The expected comparison cost is

    O(n + Σᵢ τᵢ).

Use the [half-prefix scan](PIVOT_COVER.md#how-to-skip-the-expensive-part-of-the-scan)
on all graphs together. Recurse on the first floor(n/2) vertices.
For every suffix vertex in each graph, test for an active neighbour
among the kept prefix vertices in that graph. Ask for the minimum
of the vertex and its proposed dearer neighbours, guessing the
vertex wins, and symmetrically the maximum against proposed cheaper
neighbours. Test all such sets together by [sparse maxima](../batches/SPARSE_MAXIMA.md).
Each wrong guess is charged to a suffix victim, at most twice.
The expected number of victims in graph i is at most 2τᵢ.

On the remaining suffix vertices of each graph ask for the actual
directions of all its edges, guessing the proposals. The half-prefix
lemma bounds the expected number of errors by τᵢ per graph. Use
[one graph correction](../batches/BUCKET_GRAPH.md) across the family, coalescing
a repeated pair by choosing one of its guesses. Finish every scan
on its explicit residual graph. Both primitives cost expected linear
comparisons in the number of vertices plus wrong guesses, using fresh
coins. The prefix restriction of a fixed minimum cover is feasible
there and has expected size at most τᵢ/2. Thus both terms of the
bill sum geometrically. Correlation of the scans causes no issue.

## 2. The largest active price

Find C, the largest active price or zero if none, in expected O(n)
comparisons. Sample vertices independently at rate 1/4 and recurse
on their induced graph. Above the returned price, compute a random
cover on the full ground and inspect every incident pair at its
vertices directly. All uncovered edges in that price range are
inactive, which proves correctness.

The remaining matching number has constant expectation. For each
integer a ≥ 1, take the highest positive price threshold whose
active graph at or above it has a matching of size a, if it exists.
Fix such a matching before sampling. If the remaining matching
number is at least a, the sample missed both-end inclusion for
every one of these disjoint edges, with probability at most
(15/16)^a. Sum this tail. Bipartite matching duality and the cover
bound now pay for the direct comparisons. The expected child size
is n/4.

## 3. Estimating the matching scale

When C = 0 return zero. Otherwise independently sample vertices
at rate 1/4 and recursively compute U on their induced graph.
Use B = max(C, child U). For levels λ = B/n, 2B/n, 4B/n, ...
up to C, compute covers Dλ of the active edges priced at least λ
by section 1. Return

    U = B + 2 Σλ λ |Dλ|.

Indeed, give every vertex B/n and add 2λ to every vertex of Dλ.
Every active edge price is covered by its endpoint charges, using
the largest level no higher than that price when one exists. Thus
U ≥ M. The construction also works with an empty list of levels.

Let νλ denote the corresponding active matching number. For
**any** initial level we have

    Σλ λ νλ ≤ 4 M.

To see this, greedily take disjoint active edges from highest price
down. At each level the endpoints already taken cover its graph.
Each endpoint taken at price w is billed at most 2w by the geometric
sum, and the greedy matching has total price at most M. Hence the
expected contribution beyond B is at most 16M conditional on B.
Giving each greedy endpoint its incident price also covers every
active edge. Restricting these charges to the sample bounds its
expected optimum by 2M/4. Induction therefore gives

    E U ≤ M + 34 M/2 + 16 M = 34 M.

For the work bound the level costs sum to at most 4n M/B.
Let X be the retained price of a fixed optimal matching, counting
edges with both ends sampled. Then B ≥ max(C,X), E X = M/16 and
Var X ≤ CM/16 by independence. On X ≥ M/32 the ratio M/B is at
most 32. Otherwise bound it by M/C and use Chebyshev, giving
E[M/B] ≤ 32 + 64. So the local work including computing C is
expected O(n). The estimator has one recursive estimator child of
expected size n/4. For both recursions stop on empty input. Even
an unchanged sample is harmless, by geometric decay of expected
sizes. For the expectation induction truncate at depth h with exact
mathematical values at the leaves, then apply Fatou as h tends
to infinity. Every finite run stabilises at its actual value.

## 4. Reporting witnesses

Draw the main scan independently of the estimator. Let R be the
victim rows and J the kept keys. For the analysis alone assign each
row in R to its first killing pivot. The probabilities of these
assignments are a fractional matching by [pivot symmetry](PIVOT_COVER.md#the-random-scan).
By bipartite matching integrality their expected total price is
at most M. The expected number at or above λ is at most νλ.

Take δ = min(1, ε/35). With U > 0 make a bottom band of prices
below δU/n and successive bands [λ,(1+δ)λ) starting there, up to
the largest active price. If U = 0 use just one band. Find for
each row in R an active neighbour in J in the **lowest occupied
band**. Its price is at most (1+δ) times its conceptual first
pivot price plus δU/n. Thus the total expected price is at most
(1+δ)M + 34δM. It remains to implement the searches.

* Handle the bottom band by a single batch of set minima and
  comparisons to row thresholds.
* Obtain one auxiliary cover of each other band's active graph
  by section 1. Write Aλ and Kλ for its rows and keys. For each
  row in Aλ precompute the cheapest eligible neighbour in J in
  that band, testing against the row. Batch these requests over
  all bands.
* Visit bands from low to high, skipping rows already answered.
  For remaining rows in Aλ use the precomputed tests. For every
  other pending row test only its eligible neighbours in J ∩ Kλ.
  This suffices by the cover property. One batched minimum call
  per band now costs expected O(pending rows + |Kλ|).

Conditional on the estimate, the sum of νλ is at most
(n/δ) Σ_{j≥0}(1+δ)^(-j) since U ≥ M. This pays for all auxiliary
covers and precomputed tests. Every row still pending at λ must
also have its conceptual first pivot price at least λ, so the
same sum pays for all visits. The estimates only use the main
scan's marginal law conditional on U. No load property is assumed
for the arbitrary neighbour chosen within a band.

## 5. One algorithm balancing every key under a prior

For any **fixed known distribution of input orders** there is one
randomised algorithm with the same uniform expected comparison
bound such that simultaneously for every fixed subset F of edges,

    E number of reports in F ≤ (1+ε) E ν(active edges of F).

In particular each key receives at most 1+ε reports in expectation.
The expectations here include the input. To prove this play a finite
minimax game against an adversary choosing F. For a mixed adversary
give each edge the probability of its inclusion as price. On each
order the maximum matching price is at most the adversary's mean
matching number on F, by testing the same matching against every F.
The theorem answers the mixture. Apply minimax to the convex compact
set of randomised reporting trees with the uniform cost bound and
the required scan law. It is compact since redundant comparisons
can be cached and there are finitely many orders, possible public
scan permutations and witness outputs.

This does **not** handle F chosen in response to the hidden input
under that prior. In the general minimax problem the prices may
depend on the unknown order. [Transversal sampling](THRESHOLD_COVER.md)
still has the stronger per-input guarantee at the cost of an
auxiliary optimisation. No first-pivot identity is needed for the
cover, fresh-mask bounds or the priced theorem above.

## Checks

[PricedWitness.lean](../../LinearMatroid/PricedWitness.lean) verifies the
geometric layer sum given endpoint charges, the restricted-key
test, inverse-scale inequality, and estimate and rounding arithmetic.
The probabilistic analysis, matching arguments and algorithmic
composition are written proofs. [The checker](../../scripts/check_priced_witness.py)
exhausts all 512 three-by-three active graphs and all main scan orders
with seeded prices, checking layer inequalities, the estimator formula
at three scales, band search and first-pivot price. It does not test
the recursive estimator's runtime.
