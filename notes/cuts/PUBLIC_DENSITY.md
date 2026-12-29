# One public basis nearly fills every set near the density floor

[Face rounding](FACE_ROUNDING.md) covers arbitrary marginals and every slack scale simultaneously.

Suppose M is uniformly dense on n > 0 labels. Write ρ = r(E)/n,
so r(S) ≥ ρ|S| for every S. Put

    slack(S) = r(S) − ρ|S|,     gap(B,S) = r(S) − |B ∩ S|.

**Theorem.** Given a tolerance 0 < Δ ≤ n, choose a basis B using
no weight comparisons such that simultaneously for every S,

    slack(S) ≤ Δ    implies    gap(B,S) ≤ 3√(nΔ).

For Δ = 0 one basis fills all tight sets exactly. If ρ has
denominator d we can instead get gap(B,S) ≤ d slack(S) for every
S with the same B. The square root in the general statement is
sharp even for laminar matroids with rank fraction approaching 1/2.

## Round in whichever direction is cheaper

For any integer K ≥ 1, two of the K+1 fractional parts of iρ,
0 ≤ i ≤ K, lie in the same one of K equal bins. Subtract. For
some 1 ≤ k ≤ K either kρ or k(1−ρ) has fractional part ≤ 1/K.

Suppose first that kρ = p+f with p integral and 0 ≤ f ≤ 1/K.
Take p parallel copies of every label. These copies partition into
k independent sets by the matroid partition theorem. Indeed any
subset with support A has size at most p|A| ≤ k r(A). Project
each independent set back and extend to a basis. Every label
occurs at least p times among the k bases. Thus on **every** S

    Σ_i gap(B_i,S) ≤ k r(S) − p|S| = k slack(S) + f|S|.

Every summand is nonnegative. Take any one B_i. This includes p=0.

In the second case apply the same argument in the dual and take
complements. The dual is uniformly dense, since

    slack*(E−S) = slack(S),     gap*(E−B,E−S) = gap(B,S).

The result in both cases is at most K slack(S) + n/K. Take
K = ceil(√(n/Δ)). For the denominator version take k = d and f = 0.
All choices use only unweighted structure. The basis may depend
on the tolerance, never on the tested sets.

## A matching example

Use b disjoint copies of a matroid on 2m labels, m ≥ 2. Split
each copy into m pairs of capacity one and impose total capacity
m−1 per copy. The rank in a copy is the smaller of the number
of touched pairs and m−1. This gives uniform density (m−1)/(2m).

After any B is fixed, take the empty pair in each copy. Their
union S has rank b, size 2b and zero basis labels. Hence

    Δ = slack(S) = b/m,      gap(B,S) = b = √(nΔ/2).

The same example rules out a better simultaneous guarantee by
randomising B if the tested set can see the result of the coins.

## What this gives on critical layers

Take the blocks of [critical layers](CRITICAL_LAYERS.md), including
the discarded blocks and terminals in the original crossing DAG.
An ideal is any union I of blocks closed under predecessors.
Every outsider in I has all its fundamental neighbours there,
so r(I) = |G ∩ I| for the actual optimum G.

Let M₀ count discarded labels, including terminals, and let η bound
the positive rank-fraction excess over θ of any retained block.
**Every** ideal at once has

    slack(I) ≤ η n + M₀.

Indeed its rank is the sum of its blocks' winner counts, and ρ ≥ θ.
The argument uses whole blocks. A set filled by G that cuts through
a block need not have small slack.

For a layer L take D to be the union of all strict predecessors
of its blocks. Then D together with **any subcollection of L** is
an ideal. In particular (M/D)|L is the direct sum of its block
projections. Later or incomparable basis rows are unnecessary
because each layer outsider is spanned by its own block's rows
and D. This exposes a whole family of filled sets in M itself.

Choose a deterministic tolerance Δ=o(n) dominating ηn+M₀ with
probability tending to one, using E M₀=o(n) and Markov. The public
basis above now satisfies, with probability tending to one,

* gap(B,I) = o(n) simultaneously for all hidden ideals I,
* B on **each** layer L can be edited to a basis of its direct
  sum with at most gap(B,D)+gap(B,D ∪ L) bit changes.

For the second assertion keep a maximum subset of B ∩ L independent
over D and extend in the layer. Its retained size is at least
|B ∩ (D ∪ L)| − r(D) since B is independent. So removals cost
at most gap(B,D), additions at most gap(B,D ∪ L).

For a global interpretation, match G−B to B−G along fundamental exchanges at G.
Hall holds since any subset of B−G is independent over G ∩ B
and spanned together with those common rows by its neighbours
and the common rows. Exactly gap(B,I) matched edges leave I and
none enter. This bounds the number crossing **any one** ideal.
In fact the matched edges between distinct blocks split into just
o(n) **chains**. Order those edges by putting (a,b) before (c,d)
if block b is at or before block c in the reachability order.
An antichain crosses a single ideal, the downward closure of all
its source blocks. It cannot contain a target there by the very
definition of the edge order. Conversely all edges crossing one
ideal form an antichain. By Dilworth the minimum number of chains
is precisely the maximum ideal gap. This also holds with no
asymptotics for any B and any ordered block partition with all
crossing exchanges forward.

A chain may have many edges. The bound on the number of chains
does not control their total length, and the error on any one
layer is relative to n, potentially much larger than the layer.

[Lean](../../LinearMatroid/CriticalLayers.lean) checks the covering
inequality for an individual basis, the two-endpoint edit count
and the flow identity, and both directions of the antichain and
ideal correspondence. Partition, rounding, Dilworth and the
example above are written proofs.
