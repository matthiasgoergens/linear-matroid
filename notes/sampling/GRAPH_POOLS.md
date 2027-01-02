# How much rank must a safe prediction cost?

[A common seed](SEED_POOL.md) gives a complementary pool of the same cost on balanced halves. Keeping the original half can cost more even on eight labels.

A good prediction need not give us the low-rank auxiliary matroid
needed for [matched sampling](UNION_RATES.md). Here are two exact
separations, even if arbitrary nonrepresentable auxiliary matroids
are allowed. We minimise in a strict order. All claims about what a
transcript guarantees quantify over **every** total order extending it.

Each example has t independent copies and two supplied bases of equal
size r, called sources and targets. The transcript says that few
targets can win at once. A pool X is safe with matroid Q on X if
every global winner in X wins in Q at the same prices. We minimise
the rank of Q.

| Graph per copy | r | Most target winners | Rank on all targets | Best rank on any r labels |
| --- | ---: | ---: | ---: | ---: |
| Complement of a seven-cycle | 7t | 2t | 3t | ⌈5t/2⌉ |
| Pentagon of pentagons | 25t | 4t | 8t | ⌈15t/2⌉ |

In the first row **every pool of every size** costs at least a third
of its size. Yet 2/7 < .299. In the second row the prediction misses
at most 16% of the winners, yet even changing halves cannot get down
to .299 r. These are limits on reuse of information. In both cases
another round of linear comparisons solves the entire problem.

## What a graph asks of the auxiliary matroid

Use the graph construction of [joint prices](../certificates/JOINT_PRICE.md#a-graph-inside-the-transcript).
For each vertex i take a unit vector eᵢ and a target yᵢ. We may take
yᵢ=eᵢ for a binary example. Alternatively over the rationals take
yᵢ equal to eᵢ plus 1/(2r) times the sum of its neighbours' vectors.
These form a basis by strict diagonal dominance (look at a largest
absolute coefficient in a dependence). Every prescribed comparison
then concerns a genuine exchange. Require eⱼ cheaper than yᵢ whenever
j and i are adjacent. This is the entire transcript. At fixed copy
size it can be obtained with linear comparisons on an order with
all sources first.

The earlier of yᵢ and eᵢ always wins and the later always loses.
Indeed before yᵢ all its supporting neighbours are present, while
no other target using coordinate i can precede eᵢ. Winning targets
form an independent vertex set, and any independent set can win
by putting its complementary sources first, then these targets.
This proves the third column using independence numbers two and four.

For a vertex set H define μ(H) as the minimum rank of a matroid R
on H satisfying the following tests. For each i in H let Lᵢ consist
of the **other non-neighbours** of i in H. Require

    rank_R(Lᵢ + i) = rank_R(Lᵢ) + 1.                            (1)

**This is exactly the best safe rank on the corresponding targets.**
If yᵢ wins then every cheaper target is a non-neighbour, so (1)
suffices by diminishing returns. For necessity put every source
except eᵢ first, then the targets of Lᵢ, then yᵢ, then eᵢ and the
remaining targets. This legal order forces the test. In particular
a partition into cliques gives an upper bound of one per clique
using parallel classes. A graph independent set is independent in R.

For disjoint graph components μ adds. For a lower bound, contract
all preceding components before restricting to the next. All those
vertices are non-neighbours, so each test survives and ranks
telescope. Direct sum proves the converse.

## Letting the algorithm change the pool

For any X let B be the chosen sources and H the indices of the chosen
targets whose own source is absent. The exact best safe rank is

    |B| + μ(H).                                                (2)

The sources in B must be independent by the sources-first order.
The witness order for (1) puts all B first as well, so contracting
B and restricting to H still passes every test. Conversely take
the direct sum of an optimum R and one rank-one class per chosen
source, including its target if chosen. The earlier-of-two rule
makes this safe. In particular |X| ≤ 2|B|+|H|.

For a pool of size r the optimum is therefore the minimum over H of

    μ(H) + ⌈(r−|H|)/2⌉.

Use pairs outside H and one singleton if necessary. This accounts
for arbitrary mixtures of the two halves and arbitrary randomisation
after the given transcript.

## Seven vertices already separate the two tests

Take adjacency to mean nonconsecutive on a cycle of length seven.
For h vertices of a copy the cost k satisfies

    h ≤ 3k,          h ≤ 2k+2.

For k=0 all vertices are absent. For k=1 they must form a clique,
of size at most three. For k=2 we need only rule out h=7. At full
size the two cycle neighbours of each vertex must together have
rank at most one by (1). No loops are possible. Thus vertices two
steps apart are parallel. These steps traverse the whole odd cycle,
contradicting (1). Larger k satisfy both inequalities immediately.

Deleting a vertex leaves two cliques of three by alternating along
the remaining path. Putting the deleted vertex back costs one more.
Summing the inequalities and using (2) gives the stated bounds
for arbitrary pools and for halves. To attain the half bound take
six targets in every copy, then supply the missing t labels by
taking both labels at the omitted position in ⌊t/2⌋ copies and a
singleton in one more if needed.

## Integer rounding at every pentagon

Start with a single vertex and repeatedly substitute five copies
of the preceding graph at the vertices of a pentagon. Join adjacent
copies completely. The independence number doubles each time.
The exact value on all targets after j substitutions is

    k₀=1,       kⱼ₊₁=⌈5kⱼ/2⌉.

For the lower bound use d(S)=rank_R(V)−rank_R(V−S). This is
increasing, integral, supermodular and zero at the empty set.
Test (1) says adding i to its neighbours raises d by one.
At the top level, adding a block to its two neighbouring blocks
raises d by at least kⱼ. Indeed contract the other two blocks
(the non-neighbours), restrict to this block and apply (1)
internally. The [summed pentagon inequality](../certificates/JOINT_PRICE.md#a-sharp-weighted-pentagon-bound)
therefore gives 2d(V) ≥ 5kⱼ. Round up **before** going to the
next level. This is why the second cost is eight, even though
the fractional calculation would give only 6.25 before rounding.

For attainment, partition each child into kⱼ cliques. Pair these
cliques across adjacent blocks. For kⱼ=2a place a slots on each
edge. For kⱼ=2a+1 add one slot on each of edges 01, 23 and 40.
Each vertex can inject its child cliques into incident slots.
Each slot combines at most two cliques, necessarily adjacent.

In a two-level copy, omitting s targets lowers the sum of the five
child costs from 15 by at most s, since any omitted vertex could be
restored as a singleton. The same inequality gives 2μ(H) ≥ 15−s.
Sum over copies and use (2) to obtain 2 rank(Q) ≥ 15t on any half.
With one vertex omitted the five clique counts can be 2,3,3,3,3.
Edge multiplicities 1,2,1,2,1 in cyclic order pair them into seven
cliques. The same filling construction as for the seven-cycle now
attains the half bound.

## How to bypass a large rank on a general transcript

One can exploit the graph idea without a representation. Write Dᵢ
for the known strict predecessors of target i. Draw i → j for
distinct targets if

    i belongs to cl_M(Dᵢ ∪ Dⱼ ∪ {j}).

If j is cheaper than i then i loses. For every i find the cheapest
member of its closed outgoing neighbourhood (include i itself).
[Batched minima](../../THEORY.md#verification-and-sampling) take
expected linear comparisons. Every target other than a reported
self-minimum is now a certified loser. Self-minima induce an acyclic
digraph since every remaining arrow strictly increases in price.
Thus we may replace the auxiliary rank bill by the maximum size
of an induced acyclic subset, paying one extra batch. In the graph
examples each original edge occurs in both directions, so at most
the independence number remain. Comparing each target to its own
source instead solves those examples exactly.

More generally a linear preparation giving an expected
minimum feedback vertex set size of Ω(n) on every two-base
input would suffice for [linear optimisation](../projections/PARTIAL_STEP.md)
since the certified losers meet every cycle, with dualisation to turn losses into wins.
In fact it is necessary in this unrestricted preparation model.
Run an exact solver and take all targets. For a certified loser i,
Dᵢ already spans i, since an extension can put just Dᵢ before i.
All losers thus form a complete bidirected graph. The point of the
criterion is that the preparation need not identify a single loser.
In the graph examples every target can still win individually.

[Lean](../../LinearMatroid/GraphPools.lean) checks the local rank tests
under restriction and contraction, the blocking test, a parallelism
step, the pentagon rounding and slot counts, and the numerical lower bounds from the
local inequalities. The graph constructions, witness orders and
assembly are written proofs.
