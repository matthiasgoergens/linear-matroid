# Only the unmarked vertices set the sampling scale

A reference basis can have a quadratic number of exchanges, almost
none improving. Even the improving graph can have vertices of
enormous degree. The [hidden rank search](DENSE_RANK_COVER.md)
can now use a smaller scale determined by the improving graph
**after ignoring the degrees of the hidden marks themselves**.
The algorithm knows neither the graph nor which vertices to ignore.

We also show how to recover every edge incident to the vertices
removed by arbitrarily many rounds of bounded-degree peeling, at
one linear cost. This allows a separate public optimisation on
those vertices.

## The comparison theorem

Fix a single public bipartite proposal graph on n labels in strict
order. A column beats a row when cheaper. Only proposed pairs on
which this happens are edges. Mark rows D and columns H so that
every remaining column has degree at most two after removing the
marks. Give any rational public score in [−n,n], changing by at
most one per added or removed mark. There is no submodularity
condition. Work other than weight comparisons is free.

For a hidden feasible solution take d ≥ 1 bounding the **full active
degrees** of the unmarked vertices, and put ℓ = ceil(log₂(2+d)).
A private neighbour is an unmarked neighbour. For fixed c > 0
and C ≥ 0 require

* at least cℓ log₂(2ℓ) private neighbours at each marked row,
  with up to Cn/ℓ exceptions,
* at least cℓ private neighbours at each marked column.

For each fixed ε > 0 one algorithm uses expected O(n) comparisons
and returns feasible marks with expected score within εn from below
of the best such solution, on each order. More generally subtract
the number of unmarked vertices exceeding d from the benchmark,
and optimise d as well. All the degrees here count improving edges.
We do not require that the output itself meet the degree promises.
The algorithm can always include all marks as a fallback.

Apply this with the fundamental graph and the score

    r(M) − r_M(D ∪ H) − ρ |B−D|.

By [contraction and the two forests](DENSE_RANK_COVER.md#why-the-objective-works)
this yields a rank-w auxiliary problem on u labels with w−ρu at
least the returned score, with every winner correct. For example,
if the unmarked degrees are at most a fixed power of log n, the
private degree scales can now be log log n times log log log n on
rows and log log n on columns, even for a complete proposal graph.

## Guess a scale, without guessing the marks

Take a small constant δ > 0. Test scale a = 1 and the degrees
(clipped below at one) of ceil(δ⁻¹ ln(1/δ)) uniform random vertices
drawn with replacement. Direct comparisons cost O_δ(n). Fix the
benchmark and d before sampling, taking d integral and at most n.
With probability at least 1−δ one trial has a ≤ d with at most
δn vertices of degrees in (a,d]. Indeed if more than δn vertices
have degrees ≤ d, hit one of the largest floor(δn)+1 among them.
Otherwise a = 1 works. Write L = ceil(log₂(2+a)). Then L ≤ ℓ,
so the lower bounds on private degrees still hold with L and the
row exemption budget can only grow. Let b be the number of
unmarked vertices above d. There are at most b+δn unmarked vertices
above a.

For bounded L (below any fixed threshold needed below), use
[ordered jumps](../batches/SPAN_BATCH.md#a-tool-for-small-budgets)
to get each vertex's first a+1 proposed neighbours in the direction
that makes an edge, or all if shorter. The function is neighbourhood
cardinality truncated at a+1. Compare those to the vertex. Mark
all vertices above a. The remaining graph is known exactly, so
optimise freely subject to these marks. Adding them to the benchmark
loses at most b+δn on the good trial. This also handles a bounded
number of labels.

## Large L and the first sample

Take k = ceil(Kn/L) distinct uniform labels, for a sufficiently
large fixed K. We take L sufficiently large compared with K and
the other constants. Compute the first a+1 proposed sampled
neighbours per vertex by ordered jumps, cheapest first at rows,
dearest first at columns. This uses only the sampled keys. For
u ≤ k distinct sampled keys the bound is

    O(u log₂(2+n(a+1)²/u)) = O(n)

in expectation, using monotonicity in u. An extra comparison per
full list to its last entry detects overflow, meaning more than
a sampled hits. Mark overflows unconditionally. At every other
vertex the list contains **all sampled hits**. We need not find
where they end.

Use the [sample mask construction](DENSE_RANK_COVER.md#reconstruct-a-short-list-then-validate-one-entry)
on these short ordered lists. For every subset of sampled labels
ask whether each list has a hit in the subset, marking positive
and unresolved vertices. One forecast position per list suffices.
The sorted row lemma leaves ≤ δn unresolved for each mask. In
particular take the mask of unmarked sampled labels. On the good
trial, overflow adds at most b+δn false positives. All other
estimates from the construction hold unchanged. Outside probability
3δ there are at most δn missed columns, (C+δ)n/L missed rows and
at most b+3δn extra marks in total.

We need one further event. Apart from at most n/L vertices, all
vertices with degree above a² overflow. For any such vertex its
sample count has mean μ ≥ Ka²/L and variance at most μ by negative
pairwise covariance. For large L, μ ≥ 2a and 4/μ ≤ δ/L. Thus
Chebyshev bounds its miss probability by δ/L. Markov gives the
event except with probability δ. This event holds for the whole
tentative menu at once.

## Validate a menu without sorting the fresh sample

Use the [capacity menu](CAPACITY_MENU.md) algorithm on residual
graphs, grouped into trials by tentative score as in the hidden
rank search. Use L everywhere in place of its logarithm, row
allowance floor((C+1)n/L), and tolerance δ. The menu size is
exp(O(n/L)). All sample sizes are constant multiples of n/L up
to rounding, with L sufficiently large to meet the small-sample
conditions. The exponential tail bounds still absorb the menu
because L ≤ ceil(log₂(2+n)).

There is one change to each fresh sample of columns drawn with
replacement. At each row learn the first a² distinct sampled
proposals in increasing order, **before** excluding any tentative
marks. Keep all occurrences of the listed labels. In the threshold
scan ignore all other proposals. This costs expected O(n) by the
same jump bound with a² replacing a+1. All competing thresholds
at the row are in the one sorted list. There is no need to compare
every listed proposal with the row.

Here is why this suffices. Conditional on the first stage, each
candidate has a fixed full residual graph G and a fixed smaller
graph G₀ that drops all rows of original degree above a². Neither
need be known. The tested hits on the fresh sample include every
sampled edge of G₀ and are contained in those of G. This statement
holds after arbitrary exclusions of occurrences or recorded edges.
The good path in the capacity proof uses the upper inclusion, so
its weight bound still holds. For the disjoint triples witnessing
badness use G₀, fixed **before** the fresh draws. The lower inclusion
keeps every such witness. On the overflow event at most n/L
nonisolated rows were dropped. Thus the minimum deletion cost
with prices three per row and one per column increases by at most
3n/L in passing back to G. Equivalently add 3n/L to the badness
threshold before applying the original witness argument. The final
[star deletion](STAR_DELETION.md) always runs on the full proposals.

On the good events the intended entry loses ≤ b+5δn in score for
large L. The score grid loses δn. Validation needs at most 2δn+3n/L
additional marks in expectation on that trial. Failure probability
at most 5δ costs at most 10δn in expectation. Use L large enough
that 3/L ≤ δ and take δ ≤ min(1/10,ε/20). Run every scale and
keep the best feasible score. This proves the theorem without ever
identifying the good scale. The cutoff on L is legitimate since
increasing it changes only the constant of the bounded case.

## Peel a sparse part first

Fix an integer t ≥ 0. In the hidden improving graph repeatedly
remove a vertex of current degree at most t until none remains.
The remaining set is the (t+1)-core. We can recover this set and
**every edge incident to any removed vertex** in expected
O(n log₂(2+t)) comparisons, independent of the number of rounds.

Give each vertex t+1 slots. A set of edges is independent if each
can be assigned to a separate slot at one of its endpoints. This
is a transversal matroid on proposed comparisons. Use
[cell spanning](../batches/CELL_SPAN.md) to find a basis F of the
active edges in this matroid, of size at most (t+1)n. Peel F.
Keep any feasible assignment on the unpeeled induced subgraph.
Reassign every other edge of F to its first peeled endpoint.
No peeled vertex takes more than t edges. If an omitted active
edge touched any peeled vertex it could use the spare slot there,
contradicting maximality. Consequently the same peeling order
works on the full graph and the unpeeled vertices still have
degree at least t+1. The core is independent of tie choices since
a set of minimum internal degree t+1 survives any peeling.

For the two-hit search, one useful benchmark requires each
surviving column inside the core to have **no** surviving neighbour
outside the core. Outside columns may have two surviving neighbours
anywhere. This includes every vertex cover. Use the private degree
hypotheses only on the graph induced by the core. No hypothesis is
needed on the peeled vertices. To see this, impose the preceding
boundary conditions using just the known edges. For any proposed
core marks P use the public score

    max { F(Q) : Q contains P and satisfies the boundary conditions }.

This is nonincreasing and changes by at most one per mark, since
adding a mark preserves the conditions. Search the core for P using
this score. Extend the output by a maximising Q. Extra marks cannot
spoil the two-hit condition within the core. The benchmark's full
marks were available in the maximum at its core marks, proving the
same guarantee. Use core size in the error bound, subtracting a
constant from the score if needed to normalise its range. An empty
core is solved by public optimisation alone.

## Using only the row degrees

For the rank score there is a useful asymmetric alternative. Bound
only the unmarked **row** degrees by d, with b exceptions. Keep
the private degree bound on marked rows, now with at most
Cn/(ℓ log₂(2ℓ)) exemptions. Impose **no column degree hypotheses**.
Let I be any set of at most Cn/(ℓ log₂(2ℓ)) columns, possibly
chosen knowing all weights. Then the achievable expected score
is at least

    (1−ρ)|B−D| − r_{M/D}(I) − |H minus cl_M(D ∪ I)| − b − εn.

In particular this recovers the full projected rank benchmark if
that rank fits the pilot budget. Take a basis of H modulo D for I.

Use the scale trials as before and reconstruct only the row marks.
With K sufficiently large the probability of missing each
nonexempt marked row is ≤ δ²/(L log₂(2L)), by the same exponential
bound. Thus on the good events we miss at most
(C+δ)n/(L log₂(2L)) rows. Enumerate all additions of that size
or smaller to the tentative rows and all pilots of the indicated
size with ℓ replaced by L. The binomial bound gives exp(O(n/L))
entries in total. In each entry with row marks D' also mark every
column spanned by D' ∪ I.

One entry has D' containing D and at most b+3δn extra rows. Its
initial rank score is at least (1−ρ)|B−D| − r_{M/D}(I) − b − 3δn
by monotonicity of contraction and the size loss. In its residual
graph just deleting H outside the closure suffices. Use the same
score grid and validation. The capacity algorithm pays the minimum
number of further exceptional columns plus δn in expectation,
with the 3n/L surcharge for truncation. Only sampled lists at rows
are needed throughout. Each added mark costs at most one. The
same error budget suffices. In the bounded case, after marking
overflow rows all surviving edges are known, and we can optimise
the full projected score, which suffices by rank subadditivity.

## One certificate for later deletions

Build the peeling certificate at threshold t+h in a simple graph.
After seeing it we may delete any vertices and edges, provided
each surviving vertex loses at most h incident edges in total.
In particular we may delete any h vertices. Peel the surviving
certificate at threshold t. Every vertex removed this way also
peels in the original certificate at threshold t+h. Indeed follow
the new peeling order in the original graph, leaving even the
deleted vertices present. Each step sees at most h additional
neighbours. Thus all the edges incident to the newly peeled
vertices were already recovered. The full surviving graph has
the same peeling and the same remaining core as its surviving
certificate. For the argument it suffices to bound losses in the
certificate itself, which can be checked without further comparisons.

This holds simultaneously for all such deletions, including
adaptive choices. For improving exchanges it applies to contracting
basis rows and deleting outsiders, since the new graph is induced.
It need not describe a pivot to an unrelated reference basis.

## Checks

[Lean](../../LinearMatroid/ActiveScale.lean) proves that one peeling
step exposes every incident edge and leaves a maximal slot assignment
problem on the remainder. It also checks the sorted prefix inclusion
and the implication from a degree trial in the upper band. The
sampling, validation and comparison bounds are mathematical proofs.

The [checker](../../scripts/check_active_scale.py) enumerates 41,171
independent edge sets on six vertices at thresholds zero and one.
It tests the union of all possible hidden edges for each certificate,
covering 41,955 possible omissions. In 1,557 cases some omitted
edge was possible and some vertex peeled. Another 500 seeded tests
use dense graphs with attached paths and thresholds one through four.
