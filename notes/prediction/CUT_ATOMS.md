# Screening a hidden cut at intermediate degrees

[Copying membership](COPY_CUT.md) works with a degree threshold
around P log n. With expansion on small sets we can instead use
**P**, where

    H = 1+log* n,    L = ⌈H log₂(2H)⌉,    P = ⌈L(1+log₂ L)⌉.

We get a constant number of candidate masks. There is no sorting
of anchors or prior prediction. The graph itself is hidden.

## Theorem

Fix any matroid on n labels and any reference basis. Its improving
graph joins b in the basis to x outside if x is cheaper and can
replace b. Use public tie breaks. Set aside isolated labels after
one [extrema batch](../../THEORY.md#verification-and-sampling).
Their status agrees with the reference, by the fundamental circuit
and cocircuit tests. Call the remaining graph F. Put u = ⌈n/P⌉.

Suppose for fixed constants C ≥ 1, 0 < η,δ < 1 and some d ≥ P,

* maximum degree in F is at most Cd,
* for u ≤ |S| ≤ δn, at least ηd|S| edges of F leave S,
* at most Cdu edges of F cross between greedy winners and losers.

Then **expected O(n) comparisons suffice for exact optimisation
on this order**. No assumption concerns smaller minors. In
particular at d = P the last condition allows O(n) crossing edges.
The expansion requirement stops at δn. Two large regions may
have almost no edges between them.

More generally, take any simple public graph with one prescribed
comparison direction per edge. F consists of its successful tests
on the vertices still in question. The other vertices need known
bits. Give each edge a public bit prescribing whether the endpoint
membership bits should differ. Replace the last condition by at
most Cdu violations. Improving exchanges use the bit zero.
As usual computation on the transcript and matroid is free.

## Two samples

Assume d known for now. Everything below is for sufficiently large
P depending only on the constants. For bounded P use the
[general solver](../general/FUTURE_TREES.md) directly. If there
are fewer than u remaining labels, predict those arbitrarily and
repair. For the analysis call a vertex good if its degree is at
least ηd/2. Fewer than u vertices are bad, since otherwise u of
them violate expansion.

**First sample.** Make two independent requests per vertex, each
seeking one incident active edge. In a pass, all still waiting
vertices participate in round j = 1,…,J, J = ⌈(16/η) ln P⌉. Independently
sample a common set of sources at rate 1/j². Independently enable
each ordered potential edge at rate j²/d, keeping it only if its
head is a source.
For sufficiently large P we still have J² ≤ d.

Return any active enabled edge to a sampled source for each
successful tail and retire that request. This takes two set extrema
batches, separating comparison directions. Cost in expectation is
linear in the waiting tails plus the sources. For each fixed good
tail the trials on distinct neighbours in a round are independent,
with hit probability 1/d apiece. Hence failure for j rounds has
probability at most exp(−ηj/2). Total expected work is O(n), using
Σ 1/j² = O(1) and Ju = O(n) even for bad tails. Count the returned
edges with multiplicity.

**Second sample.** Independently retain each public edge with
probability A/d for a large constant A, and learn all active edges
in this sample. Guess inactive on every edge. The
[few-surprises graph theorem](../batches/BUCKET_GRAPH.md) costs
expected O(n) by concavity since the expected number of active
sample edges is at most ACn/2. Keep the two samples together as
a multigraph R. All samples are fresh, including between rounds.

## What the first sample buys

Expose only the common source sets of both passes. For analysis
discard the outgoing requests of a good vertex if in any round
of either pass it has fewer than ηd/(4j²) active sources. By the
binomial lower tail the expected number discarded is at most

    2nJ exp(−ηd/(16J²)) = O(u).

Also discard requests at bad tails. Call the resulting subgraph
of R together with the entire second sample R'. We never have
to recognise R'. The expected number of missing requests among
the original two per vertex, including failures, is O(u).

Conditional on these source sets, the probability that a
nondiscarded request returns a given neighbour is at most

    (1/d) Σ_{j≥1} j² exp(−η(j−1)/4) = K/d.

Indeed it must have had no eligible hit in previous rounds and
must enable this edge in round j. These necessary events depend
on independent tapes for distinct requests. Consequently the
upper bounds **multiply** for distinct specified requests even
if the tie choices were coordinated. This is why we thin the
sources and the individual incidences separately. It follows
also that the expected number of violated relations in R is
O(u), counting discarded requests pessimistically and using
A/d on the second sample.

## Why small sparse cuts cannot hide

Here is the counting argument conditional on the sources. A set
S of h vertices that induces a cycle in every connected component
of R'[S] has a witness with exactly h internal edge copies. Take
a spanning tree and one extra edge per component. A parallel pair
counts as a cycle.

For any specified multiset of h internal edges, the probability
that the copies exist is at most ((4K+A)/d)^h. Assign each copy
to one of the four endpoint requests or the second sample, using
distinct producers. Apply the product bounds and sum. Moreover
the coins of the second sample on the boundary of S are independent
of all these internal witness tests.

For size h, sum these witness bounds over all S and witnesses.
The result is at most

    [C₀(4K+A)]^h exp(n/d),                                  (1)

where C₀ depends on C. For a component of size m, root and order
the tree. There are at most 4^m plane shapes by a traversal word,
n root choices, at most (Cd)^(m−1) ways to follow the tree edges
in F, and at most m² ≤ 4^m endpoint choices for the extra edge.
For c components sum over at most 2^h ordered compositions, divide
by c! since every actual witness has at least that many orderings,
and sum (n/d)^c/c!. Counting invalid embeddings upwards is harmless.

For u ≤ h ≤ δn the expected number of second-sample edges leaving
S is at least Aηh. The probability of fewer than h is at most
exp(−Aηh/8) when Aη ≥ 2. Multiply this by (1). Since n/d ≤ h,
we can choose A so that the product is at most exp(−6h). Summing
over h costs less than 1/100. Thus simultaneously every such
cyclic set has at least its size in second-sample boundary edges.

Take **any** set T of size at most δn having boundary b in R.
Remove all tree components of R'[T], including isolated vertices.
If they have v vertices, at most v of their 2v requests went
internally, and at most b went outside T. Every other request
is missing. Thus v ≤ b + M, where M counts all missing requests.
The remaining set S has no edge of R' to the removed components,
so its second-sample boundary is at most b. The simultaneous
conclusion gives |S| ≤ u+b. We have proved

    |T| ≤ u + M + 2b.                                        (2)

The extra independent edge sample is important. It tests the
boundary of a set whose internal witness may itself use some
of that sample's edges.

## A constant menu and exact recovery

With probability at least 3/4, (2) holds, M = O(u), and the true
mask violates at most B = O(u) sampled relations, by Markov with
sufficiently large constants. For equalities take all masks cutting
at most B edges in R. For signed relations find any mask violating
at most B, then xor it with every such candidate. The resulting
masks cut at most 2B edges since on a crossing at least one of
the two original masks violated the relation. Undo the xor when
predicting. If there is no such mask the trial can fail.

Start with one piece. Whenever any mask cutting at most 2B splits
a piece into two parts each larger than δn, split it. There are
at most 1+1/δ pieces and the boundary of each is O(B), since each
split adds at most 2B. At termination the smaller side of each
mask in each piece has at most δn vertices. Its boundary is O(B)
by the same inequality. By (2) it has O(u) vertices. Enumerate both
constant bits on every piece. Some combination therefore misses
only O(u) labels on the good event.

Interleave [exact repairs](../repair/SAMPLE_POTENTIAL.md) of these
constantly many masks. The good one costs expected O(n+Pu) = O(n)
on fresh coins. Limit a trial to a sufficiently large constant
times n comparisons, restarting independently on failure. By
Markov and the good event this succeeds with constant probability.
Every completed repair is exact. Interleave the general solver
for an unconditional cap. One may use a relaxation's optimum as
the target if it differs from the desired answer in O(u) bits.

The degree scale need not be supplied. With m remaining vertices,
sample m independent ordered pairs with replacement, allowing
loops as misses. Count active hits. The mean is the average degree,
between ηd/4 and Cd when m ≥ 2u. The count lies within a factor
two with high constant probability for large P. Divide by 2C,
giving a lower estimate within a constant factor, and adjust the
degree constants accordingly. Clamp the estimate to at least
ηP/(8C). For m < 2u just repair. Fixed structural constants
can be handled by interleaving a countable list of parameter
choices with positive constant shares for each choice.

## Limits

The [Lean file](../../LinearMatroid/CutAtoms.lean) proves the
recursive partition lemma, the cut inequalities behind it, the
tree removal accounting and the endpoint count. The probability
and full algorithm arguments are written proofs.

For the private fallback problem, crossing improving edges are
exactly active edges in the switched submatrix. The result handles
intermediate degrees even with many such edges concentrated at
a few vertices. It still needs expansion. A disjoint union of
many medium dense pieces can violate it. One possible next step
is to solve the orientations of these pieces jointly instead of
enumerating every combination.
[Hidden regions](CUT_REGIONS.md) does this for assignments under
expansion through half of each region.

## A family in the new degree range

Use m ordinary and m extra vertices on each shore of a private
fallback instance, n = 4m. The four bands in cheap-first order are
ordinary real items, extra fallbacks, extra real items, ordinary
fallbacks. Match the ordinary shores by a perfect matching.
Between ordinary jobs and extra items, and independently between
extra jobs and ordinary items, put a sparse expanding bipartite
graph as constructed below. Use no other edges.

The cheapest half is feasible. The matching edges are the only
crossing edges, and every edge is active. Both wings have degree
between d/2 and d for d = P, well below the earlier copying
threshold. The price bands make this particular order easy.
The point is to exhibit the graph hypotheses, which the algorithm
uses without knowing any bands or the answer.

For each wing take d independent uniform perfect matchings, merging
parallel edges. With probability tending to one the resulting
simple graph has minimum degree at least d/2. For a fixed vertex
the probability of fewer than d/2 distinct partners is at most
2^d (d/m)^(d/2), by choosing the repeat positions and conditioning
on earlier partners. Sum over the vertices.

For a set of h vertices in the wing let a and b be its shore sizes.
Before merging, the probability of at least t = ⌈dh/8⌉ internal
edges is at most

    binom(da,t) (b/m)^t ≤ (8e h/m)^t.

Indeed specify the t left incidences. Within a matching the partners
are drawn without replacement, so requiring them all to be among
b vertices costs at most the displayed product. A union bound over
at most (2em/h)^h choices for each h shows that with probability
tending to one no such set exists for 1 ≤ h ≤ c m, with c a small
absolute constant. For example take 8e c < 1/2. For d > 8 the
bound per size is at most [(2e/c)(8e c)^(d/8)]^h, summable to o(1).
Merging only lowers the internal count. Hence each such set has
at least dh/2 − 2(dh/8) = dh/4 outgoing edges. Sum the two wing
bounds to get the required expansion with δ = c/4 and η = 1/4.
