# Deterministic optimisation excluding a sum of four-element circuits

[Paths with a common cut](PATH_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when a direct sum of t circuits of size k+1 is excluded
as a minor, for every fixed k. The dual exclusion alone also suffices.

**Theorem (written proof).** If a matroid has no minor isomorphic to
a direct sum of t four-element circuits, t ≥ 1, exact minimum basis
takes deterministic worst-case O(n log₂(2t)) weight comparisons.
The dual exclusion of t rank-one classes of four elements also suffices
on its own. Break ties publicly and allow free structural computation.

This includes excluding a sum of triangles by contraction. The key
change from [the two-exclusion proof](STAR_FILTER.md) is what we ask
of a deterministic sample. It can leave arbitrarily many challengers
to one basis member. Many challenges to pairs can also be left
untouched. We give the simpler triangle argument along the way.

## 1. Which challengers need prices?

Suppose rank r is at most n/D for D = 196608. Rank zero is free.
For any candidate basis F let N(y) be the fundamental support of an
outsider y. Ignore loops. Call the members of N(y) dearer than y its
bad partners. Write b(y) for the dearest support member.

We designate some outsiders with bad partners as targets. For
each target we need an integer price satisfying

    position(y) < P(y) ≤ position(b(y)).                       (1)

We need a public menu of 2^O(n log₂(2t)) simultaneous proposals
covering every F and weight order. The target set can depend on both.
No proposal is given to the algorithm. A mask names F in n bits.

**Three or more bad partners.** Target them all. Use the
[interval menu for query extrema](../batches/PARKED_EXTREMA.md#how-to-get-the-menu)
on the supports in reverse order, converting ranks back. A price
between the third dearest and the dearest suffices. Indeed t supports
each having three private basis keys would yield the forbidden minor.
Contract F outside the private triples and keep just those triples
and their outsiders. The fundamental supports restrict to the triples.
The total rank 3t equals the sum of the circuit ranks, giving a direct
sum. All of this works for an arbitrary F.

For **triangle exclusion** use two instead of three throughout this
paragraph. This handles all outsiders with at least two bad partners.
Skip Section 2 in that case.

## 2. Two bad partners and a four-element circuit

Take just the outsiders with exactly two bad partners. Group them by
their dearest partner b, writing c(y) for their second dearest.
In each nonempty group let u be the cheapest of these second partners.
Call y early if y < u and late otherwise. The challenger attaining
u is early. The early part branches if it has at least two distinct
second partners. **Target all early challengers in branching groups.**

Send masks for the two-partner outsiders and the early ones. Their
ordered bad pairs are recoverable from two histograms over F.
Counts of appearances in the top two determine the unordered pairs
by unique maximisation of total position, since any other assignment
with the same counts would tie. Counts of first places similarly
determine the maxima. Both cost O(n) bits in unary.

For each branching group i choose publicly two early challengers x,y
with different seconds c,d. Its witness uses these challengers and
the triple b,c,d. Project by contracting the other members of F and
restricting to these five labels. The supports are exactly {b,c}
and {b,d}, since both challengers precede every second partner in the
group. Eliminate b from the two fundamental triangles. The resulting
circuit is all of {c,d,x,y}. Indeed the fundamental cocircuits at
b,c,d meet these four labels in {x,y}, {c,x}, {d,y} respectively.
A circuit cannot meet any of those cocircuits exactly once.

Give i the price interval

    [1 + position(last early challenger of i), position(bᵢ)].

Put an arc j → i for i ≠ j whenever the support of either chosen
challenger of i contains a member v of the witness triple of j.
This is a public graph given the description. The lower endpoint
at j is at most position(v), which is at most position(bᵢ), the
upper endpoint at i. Shared triple members also give arcs since
every member is used. An independent t-set would thus have disjoint
triples without cross incidences. Project onto all its witnesses
together. Again rank additivity gives a direct sum, and deleting
the centres b gives the forbidden circuit sum.

Apply the [interval coding lemma](../prices/CIRCUIT_PRICES.md#1-intervals-with-weak-precedence-constraints)
to obtain one price per group using O(n+r log₂(2t)) bits. Assign it
to all early challengers in that group. This proves (1). Combining
the two menus, with target masks and blanks elsewhere, still takes
O(n log₂(2t)) bits.

## 3. Choose a sample and read the bad partners

Use [the simultaneous probes and hitting set](UNIFORM_FILTER.md#2-make-simultaneous-one-sided-approximations).
Forecast P(y) in the insertion procedure, then forecast the last
chain member through P(y) in the row procedure. Each costs
O(n log₂(2t)) comparisons for error n/64. Let U(y) be the first chain
member certified at or after y, possibly y itself or infinity.
For every completion and F, all but n/32 targets satisfy U(y) ≤ b(y).
Indeed a retained y suffices, and otherwise a successful insertion
separation and row probe give a certified upper bound through P(y).

Crucially use **the actual maximum** in the core

    K_F = { nonloop outsiders y with U(y) ≤ b(y) }.

Every member really challenges F. Counting all hypothetical cores
needs only F, the histogram of maxima across all supports and one
prefix length in public U order per maximum. This gives at most
binom(n,r)^3 masks regardless of the price menu. By the hitting
argument choose at most n/8 labels meeting every listed mask of
size at least n/8 and adjoin any basis. Solve this sample recursively.
Its optimum F has K_F disjoint from the sample by the exchange test.
Thus **fewer than 5n/32 targets** remain.

Now F is known. Find the first three support maxima, where present,
by three [parked extrema](../batches/PARKED_EXTREMA.md) calls, removing
each answer from its own query. After deleting at most j incidences
per query the exclusion parameter grows to at most (2j+1)t. Otherwise
take that many queries with private triples in the trimmed graph.
Draw arrows to other queries whose chosen triples meet the deleted
incidences of the source. Outdegree is at most j since the triples
are disjoint. Every induced subgraph has average undirected degree
at most 2j. Greedy independent set extraction gives t original private
triples, a contradiction. For triangles use private pairs instead.

Compare each outsider with the returned keys. We can now identify
every target, including all branching groups, with linear extra work
for grouping and finding the minima u. No comparison to an absolute
rank is made.

## 4. Compress the untargeted challengers

Keep F and all targets. Outsiders without bad partners lose, since
their entire support precedes them.

**One bad partner.** Keep the cheapest challenger per partner b.
For any later challenger, b is spanned by the earlier challenger
and its other, cheaper support members. Thus the entire support of
the later challenger is spanned before it arrives. It loses.
This finishes the triangle case.

**Late challengers with two bad partners.** For y in the group of b
let x attain u. Then x < u < y. The fundamental circuit of x spans b
using x, u and still cheaper keys. Thus b is already spanned before y.
Treat y as a singleton challenger to c(y), in the same pool as ordinary
singletons. This works also when the retained cheapest challenger is
itself late. All its support except its effective partner is spanned
before its arrival, so it spans that partner in time for every later
one. We only need existence of the earlier witnesses in the original
ground set. They need not themselves survive filtering.

**Early nonbranching groups.** Each has a fixed bad pair S={b,c}.
Contract F outside S, restrict to the group and keep its minimum
basis of size at most two. A rank-two scan takes linear comparisons
by selecting the minimum nonloop and then the minimum outside its span.
Every projected rejection y loses globally. In detail, let L be the
members of F outside S cheaper than y. All earlier group members and
y are spanned by S ∪ L. The remaining contracted elements are
independent over S ∪ L, since F is independent. Adding them cannot
alter the rank gain of y over L and earlier group members. Hence
zero gain in the projection implies zero gain in the original order.
This is the [projection test](../structure/PROJECTION.md#a-rank-test-for-lifting-a-projection).

Keep at most r effective singleton and 2r early group representatives.
Solve the retained restriction recursively. All omitted labels are
global losers, so this gives the original optimum. Total child size is

    (n/8+r) + (r+5n/32+3r) ≤ n/3.

## 5. Arbitrary rank

Orient a general call, dualising and reversing weights if needed, so
the working matroid excludes t rank-one classes of four in direct sum.
If its rank is at most n/D use [the parallel-class low-rank step](STAR_FILTER.md#1-a-one-sided-low-rank-step)
with k=3. Otherwise run [the nomination and restoration steps](STAR_FILTER.md#2-get-many-distinct-nominations-at-low-suspension-cost)
with the following adjustment for rank r ≥ n/D. Put A=D+1 and
η=1/(16 D A⁴). In the four rounds indexed 0 through 3, with hᵢ
suspensions and wᵢ distinct nominees, we have

    h₀ ≤ ηn,   hᵢ₊₁ ≤ hᵢ+wᵢ,   w₃ ≥ r−h₀.

With z=max(0,maxᵢ(wᵢ−D hᵢ)), iteration gives w₃ ≤ A³(D h₀+z).
Hence z ≥ n/(2 D A³). Use a maximising round. Its restoration call
has size w+h, rank h in the reversed dual, and D h ≤ w. This is
exactly the low-rank **circuit** case proved above. The remaining
general call has size n−w. Count low-rank calls at half size and
general calls at full size. The children weigh at most n−w/4 for
a dense call and at most two thirds of the parent weight for a
low-rank call. Hence total comparisons are O(n log₂(2t)).
All calls inherit their oriented exclusions under minors and duality.

## Limit and formal scope

The straightforward extension to five-element circuits fails.
Arbitrarily many triangles on a shared basis edge can form the
graphic matroid of K_{2,m} plus the edge between the two hubs.
Its longest cycle has length four, and contraction and deletion
cannot increase maximum circuit size. More distinct second partners
alone cannot force a longer circuit.

[Lean](../../LinearMatroid/TriangleFilter.lean) verifies the separator
inequality, the ordinary and effective singleton closure arguments,
unlocking a partner and the child and dense-round arithmetic for
triangles and four-element circuits. The menu construction, circuit
packing, rank-two projection application and end-to-end assembly are
written proofs. No RAM-time claim is made.
