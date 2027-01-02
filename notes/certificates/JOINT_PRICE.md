# Charging errors jointly can beat every mixture of contractions

[Graph pools](../sampling/GRAPH_POOLS.md) give exact minimum safe auxiliary ranks on these graph transcripts, even when the pool may mix sources and targets.

[Sampling whole predecessor sets](../sampling/PACKET_SURPLUS.md) converts joint price directly into certified decisions with a recursive bill depending on the distribution of the first users.

Take a basis of sources and a disjoint basis of targets. We minimise.
Our evidence consists of comparisons from sources to targets. Every
comparison in the example below is a fundamental exchange. How many
targets can still win together?

* There is an exact local potential test on any matroid, even with
  arbitrary precedence constraints.
* On two binary bases the best fractional cover by
  [suspensions](CONTEXT_SUSPEND.md), even using extra vectors in an
  extension, can overcharge by an unbounded factor.
* At the [noisy prediction](NOISY.md) penalty of 96, one transcript
  gives positive linear credit for predicting **all** targets lose.
  The fractional test gives no positive credit for **any subset**.

This concerns the use of evidence already bought. It is no lower
bound on acquiring better evidence. In particular there is an easy
extra comparison per target on these examples.

## The exact test

Let D be the targets and R(x) all strict predecessors of x in the
transitive closure of the known comparisons. On sets of labels take
a nonnegative increasing function f, zero at the empty set. Impose

    f(S+x) ≥ f(S)+1   if x ∈ D, R(x) ⊆ S and r(S+x) > r(S).

The minimum f(E) is exactly the maximum number b of target winners in
a compatible order. One direction telescopes on the actual scan.
For the other take f(S) to be the longest [run](../interleavings/TREE_PEEL.md) contained
in S, counting targets and requiring their predecessors also to lie
in S. A run appends x if it raises rank over the previous targets
and all predecessors required so far, including R(x). The local
inequality follows by appending x to a longest run in S.

To realise a run, just before each x insert its missing predecessors
in topological order. The union of the previous targets and their
predecessors is an ideal. Transitivity ensures all new requirements
are met, and the strict rank increase prevents x from already being
present. Finish in any legal order. Conversely the winning targets
of any legal scan form a run by diminishing returns. This removes
the disjointness restriction in the scheduling argument.

The same construction can work on flats by requiring the run and
its predecessors to be contained in the flat and closing S+x.
This gives an exact potential on the lattice of flats. In particular
it makes sense to ask what happens if we only use rank differences.

## A graph inside the transcript

Use one basis vector eᵢ per vertex of an undirected simple graph.
Over the binary field put

    yᵢ = eᵢ + ∑_{j adjacent to i} eⱼ.

Require every neighbouring eⱼ to precede yᵢ. Do not require eᵢ to
precede it. The source basis is optimal in the order with all sources
first, and every requirement is a genuine exchange.

**The exact price on any subset of targets is the independence
number of the induced graph.** If adjacent targets i,j win in that
order, by the time j is scanned we have yᵢ and its neighbours,
hence eᵢ, and we already had eⱼ before yᵢ. Thus yⱼ is spanned, a
contradiction. Conversely put all neighbours of an independent set
first, then its targets. Each introduces a fresh coordinate.

More generally this works in any matroid if each yᵢ and eᵢ span
each other modulo the prescribed neighbours and the sources are
independent. In a directed graph use incoming neighbours. For each arc j → i between winners, j must win first. Otherwise eⱼ
precedes yᵢ and is available together with all of j’s required
sources when yⱼ is scanned. Thus the winners induce an acyclic
graph. Conversely use a topological order of an acyclic subset,
inserting each target's missing sources just in time. Earlier targets
and all required sources so far lie in the span of coordinates other
than the current one.

## What fractional contractions can prove

Allow any number of seed sets H in arbitrary matroid extensions
preserving the given restriction. For each pay a nonnegative
multiplier times its rank. It covers i to that extent in multiplier
units if H and the prescribed sources span yᵢ. Require total coverage
at least one per predicted target. Each seed can pay for at most
r(H) covered winners by contraction, so this is sound.

On source coordinates X a seed gives the function

    d(X) = |X| + r(H) − r(H ∪ {eᵢ : i ∈ X}).

It is increasing, supermodular, zero at ∅ and costs at most r(H) on
the whole set. Its marginal at i given its neighbours Nᵢ is one
when the seed covers i, since yᵢ and eᵢ are interchangeable there.
Consequently every fractional cover gives an increasing supermodular
d by summing with the multipliers, with

    d(Nᵢ+i) − d(Nᵢ) ≥ wᵢ,

where wᵢ is one for a prediction and zero otherwise. The lower bound
below allows **every** such d. This also covers any flat potential
of the form λr−q with q submodular on sets and constant on closure,
since rank on the source coordinates is modular. We make no such
claim about potential tests on a newly refined transcript.

## A sharp weighted pentagon bound

We adapt the pentagon powers of [Blasiak, Kleinberg and Lubetzky
on index coding](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf#page=12).
The graph construction above transfers their separation to exchange
comparisons. Here is a direct proof with arbitrary nonnegative demands.

Let G₀ be one vertex. Make Gₖ₊₁ from five copies of Gₖ, joining
consecutive copies completely around a pentagon. Then

    |V| = 5^k,     b(V) = 2^k,     ∑ wᵢ ≤ 2^k d(V).

The independence number follows by choosing two nonadjacent blocks
at each step. The targets really are a second basis. Each graph has
even degrees. In a kernel vector of I+adjacency sum the equations
in each odd-sized block over the binary field. The five block sums
satisfy that each three consecutive sums add to zero. They have
period three and five, so all are equal and zero. The remaining
equations are internal and induction finishes, starting with [1].

For one pentagon let A,B,C,E,F sum d over singletons, edges,
diagonals, consecutive triples and four-sets respectively. Put
G=d(V), W=∑wᵢ. Then

    2A ≤ C,    C+W ≤ E,    2B ≤ E+A,    2E ≤ F+B,    F+W ≤ 5G.

The first, third and fourth follow by supermodularity on disjoint
singletons, overlapping edges and overlapping triples. The others
charge each vertex given its neighbours or all other vertices.
Elimination gives W+A ≤ 2G.

Apply this to unions of whole blocks. For a block I with neighbouring
blocks of union N, use the internal function d(N ∪ X)−d(N) on X ⊆ I.
Its internal demands are precisely those required by the original
inequalities. Thus by induction the block marginal pays at least
the sum of its demands divided by 2^k. The pentagon inequality at
the parent proves the claim.

For full demand equality is attained even by fractional seeds.
At each level choose an edge and take the same lower-level clique
in both copies. These 5^k cliques each contain 2^k vertices, each
vertex in 2^k cliques. For each clique take the sum of its source
vectors as a rank-one seed with multiplier 1/2^k. It supplies every
member's missing coordinate given the neighbours. Hence the exact
fractional cost is (5/2)^k and the ratio is (5/4)^k.

## The repair threshold

At k=5, take t disjoint copies. The exact score for predicting all
targets lose is at least

    (3125 − 96 · 32)t = 53t.

The polarity is allowed by duality. Any subset of s targets has
fractional cost at least s/32, by summing the block lower bounds
using supermodularity across disjoint copies. Thus even optimising
the subset gives no positive score by this method. The transcript
can arise from O(n) comparisons by testing every prescribed pair
within these fixed-size copies on an input with all sources first.

There is an important escape. Compare each target against its own
coordinate too. If that coordinate is cheaper the target loses,
and otherwise the target wins. Every other target using that
coordinate requires the coordinate first, so it is still fresh. This solves the example in one more round.
The separation tells us where to use the exact test when pricing
evidence, without ruling out adaptive acquisition.

[Lean](../../LinearMatroid/JointPrice.lean) proves the local potential
equivalence for runs, the summed pentagon inequality, iteration of
the factor two and the score arithmetic. Realisation by a legal
order, the graph reduction, the binary bases and the derivation
of the block inequalities are mathematical proofs above.
