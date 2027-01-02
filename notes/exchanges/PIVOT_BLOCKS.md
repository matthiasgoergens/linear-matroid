# Process many failed projections in parallel

[Lifting a projection](PIVOT_CLAWS.md) returns a certificate even
when it fails. Instead of restarting, divide the witnesses into
disjoint blocks and lift all their tests in one batch. A failure
can now spoil the savings on only one block. The combinatorial
question is how small the blocks can be while still saving a
constant fraction on each successful projection.

## Result

Minimise with strict tie breaking and a reference basis B. For the
true answer G let X = B−G and Y = G−B, of size k each. Assume the
fundamental graph on X and Y has maximum degree two. Define D as
the sum of the following two counts in the original fundamental
graph.

* Common rows with at least three cheaper neighbours in Y.
* Common columns with at least three dearer neighbours in X.

**Theorem.** For every fixed ε > 0 an exact algorithm takes expected

    O_ε(n + k D^ε)

weight comparisons on this input, plus the cost of choosing B.
The algorithm needs neither D nor k. The constant depends on ε.
The theorem also holds with D replaced by the number of failed
blocks actually charged in the run. As usual verify the proposed
answer and fall back on failure. Structural computation is free.

In particular **any fixed polynomial bound on D in n/k suffices
for linear comparisons**, allowing unboundedly many vertex-disjoint
claws. This complements the earlier [packing bound](PIVOT_CLAWS.md),
which can be better when a few shared contacts account for many
centres. It does not settle the case k and D both proportional to n.
One can interleave both algorithms and the
[unconditional path algorithm](CHANGED_PIVOTS.md).

For example take a binary path of k changes per shore with all
outsiders first. As in the [claw example](PIVOT_CLAWS.md#result),
extra unit rows placed between the columns and the path rows stay
common. Take ⌊k/3⌋ extra rows on disjoint triples of columns, and
⌈k^(1+α)⌉ further rows on pairs of columns, for any fixed 0 < α < 1.
The triples give an unbounded packing. The theorem with ε = α
gives linear cost regardless of the pairs. The example illustrates
the parameters, without claiming a lower bound for other methods.

## A small dense subgraph

Use a multigraph with loops allowed, counting a loop once as an
edge. Take integers r ≥ 0 and d ≥ 1. Put

    s = 2^r,    b = 3·5^r.

**Lemma.** A graph on v ≥ 1 vertices with at least 16dv edges
has a nonempty subgraph with e edges on u vertices satisfying

    e ≤ b(e−u),      e ≤ b(1 + v/d^(s−1)).                    (1)

For r = 0 take any 2v edges. For the induction step peel vertices
incident with fewer than 8d edges. Some graph remains, with v₀
vertices and at least 8dv₀ edges, since at most 8d edges were
lost per removed vertex. Two loops at one vertex or three parallel
edges on two vertices already suffice. Otherwise each vertex has
at least 3d distinct neighbours, counting no loops.

Take a maximal collection of centres with disjoint closed
neighbourhoods. Their number c is at most v₀/(3d) and every vertex
is within distance two of a centre. By simultaneous breadth-first
search partition the graph into c rooted trees of height at most
two. Contract the tree edges, retaining all other edges including
loops and multiplicities. There are at least

    (8d−1)v₀ ≥ 16d²c

edges. Recurse on this graph with r−1 and d².

Lift the selected edges and add tree paths from both endpoints to
their centres. If there were e' selected edges and u' centres used,
this adds t ≤ 4e' edges and leaves at most u'+t vertices. The
excess of edges over vertices cannot decrease. The edge count grows
by at most five, which accounts for the factor in b. Finally

    c/(d²)^(2^(r−1)−1) ≤ v/d^(2^r−1).

This proves (1). The lemma uses no edge weights.

## The block rule

Use the [two ordered copies](PIVOT_SCREEN.md#two-copies-keep-the-right-price-inequalities)
with the full row-minimum pivot batch in each. Do **not** freeze
columns or skip pivots. Here kᵢ denotes the current number of
changes per shore in the copy under discussion.

Obtain the usual pairs and witnesses by [pair questions](PIVOT_ENDPOINTS.md#one-extra-batch-per-round).
Each successful pair settles one common row. Each failed pair gives
a distinct witness with two certified cheaper winning columns. Use
a shared minimum on all its other certified neighbours to retire
a witness with a third cheaper certified contact as common. All
remaining witnesses have exactly two cheaper contacts among the
certified columns. Regard each as an edge joining those two columns.
There are at most kᵢ vertices.

Repeatedly take a **smallest** nonempty edge set with e ≤ b(e−u),
where u counts its incident vertices. Remove these edges as one
block. Vertices can be shared. When no such set exists, leave the
remaining witnesses alone. Only the first inequality of (1) is used
by the algorithm.

For each block use just its own u endpoints as the certified set
and its e witnesses as the rows in the [lifted screen](PIVOT_CLAWS.md#lifting-the-screen-on-any-matroid).
Both cheaper contacts of every witness are present. Each projected
solve costs expected O(e+u) comparisons, including any preparation
of predecessor information. Form all full fundamental circuit
queries for all the blocks before asking for their minima. One
shared extrema call suffices since there is at most one query per
witness. This last step matters because the lifted circuits can
contain arbitrary labels from outside their blocks.

* On success retire at least e−u ≥ e/b common rows.
* On failure retire the common centre of one exposed claw. Leave
  the other witnesses in that block alone.

Commit the pivots and share common retirements as usual. No failure
causes a restart. The cost per round is expected linear in the live
size, including all the block solves.

Distinct failed blocks charge distinct common centres, even across
rounds, since their witnesses are disjoint and charged centres retire.
The [ordered pivot rule](PIVOT_SCREEN.md#two-copies-keep-the-right-price-inequalities)
never increases the number of cheaper changed contacts of a surviving
common row. So every charged centre was counted in D originally.
The second orientation charges a disjoint set of labels.

## Choosing the scale only in the proof

Let F be the total number of failed blocks across both copies. Put
d = max(1,⌈F^(1/s)⌉). Call the remaining edges a tail as soon as
their number is less than 16d kᵢ, also treating the empty graph as
a tail. Even if some tail edges enter blocks, charge them all.
Before the tail, (1) bounds the size of each chosen block because
the algorithm always takes a smallest eligible set.

If fᵢ blocks fail before the tail, the number mᵢ of witnesses we
charge for the tail and for pre-tail failed blocks satisfies

    mᵢ ≤ 16d kᵢ + b fᵢ(1 + kᵢ/d^(s−1))
       ≤ (16+b)d kᵢ + b fᵢ,

since fᵢ ≤ F ≤ d^s. The argument also works using d chosen from
D in place of F. This avoids any dependence of the cost estimate
on the random choices of the solves. For the run-dependent version
fix public tie breaking in every unweighted choice, including which
failed centre to retire, so F is fixed by the order.

For clarity let a be the current common row count, p the number of
pairs and j the number of unpaired non-self nominations. We have
2p+j ≤ a+kᵢ and j ≤ kᵢ. If t rows retire from the pairs, then
p ≤ bt + mᵢ. Counting self-nominations as well gives a'+t ≤ 2p+j
and a'+t ≤ a+kᵢ. Consequently

    a + 2b a' ≤ 2b(a+kᵢ) + kᵢ + 2mᵢ.

Sum in both copies. Each copy's kᵢ falls by a factor at most 3/4
per round, so the sum of the kᵢ is at most 8k across both copies.
The sum of fᵢ is at most F ≤ D ≤ n. Thus the expected cost is
O(b(n+kd)). Choose r with 1/2^r ≤ ε to obtain the theorem.

## Scope

[PivotBlocks.lean](../../LinearMatroid/PivotBlocks.lean) checks the
density amplification, excess and size inequalities for lifting a
subgraph, exponent recurrence, failed-volume bound and round bill.
The graph construction, projected solves and the whole algorithm
remain written proofs. The degree assumption on the changed graph
is still essential to this analysis. An exposed third contact alone
does not certify a common centre for arbitrary degree.
