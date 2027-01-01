# Round marginal counts and check the squares

[Refining two rounded ranks](RANK_LADDER.md) lets the uncertainty budget move between coordinates, with no fixed allowances.

Can we compress the counts of a grouped matroid directly, without
[decomposing its rank](WEIGHTED_BRACKETS.md)? Here is a sufficient
condition with **two ordinary calls and no other comparisons**.
It can be tested after seeing comparisons. There is also a version
where some squares fail, charged by rank.

Let v labels share m keys with public tie breaks. Let f(S) be the
rank of all labels with keys in S, and aᵢ the number at key i.
Take any known precedence order P on keys. We only need f on ideals
of P, since these are exactly the possible prefixes. Write dᵢ(S)
for the marginal when i can legally be appended to S.

## A local test

Choose a scale q ≥ 1, say rational. At each legal step label the
edge by an integer hᵢ(S). Require

1. For each i the labels decrease weakly as S grows by inclusion.
2. Whenever i and j are distinct legal next keys, require

       hᵢ(S) + hⱼ(S+i) = hⱼ(S) + hᵢ(S+j).                     (1)

Let bᵢ be the range (maximum minus minimum) of hᵢ. Let eᵢ be
the maximum range of dᵢ among steps with the **same** hᵢ label.
Then the ordinary solver volume is at most

    Σᵢ bᵢ + Σᵢ eᵢ.                                            (2)

In particular use nearest integers to (dᵢ(S)−zᵢ)/q, with arbitrary
fixed offsets zᵢ and consistent tie breaking. Condition 1 holds
automatically. If (1) passes then (2) is at most

    v/q + m + mq.

Thus q near √(v/m) gives O(√(mv)) volume. Even nonlinear rules
can use (2). For example h may distinguish two far apart values
by just one unit. The scale plays no role after choosing the labels.

**Proof.** Subtract the minimum at each key from its labels.
Integrate the new labels from the empty ideal to each ideal I
to define g(I). Every two legal listings of I are connected
by swaps of consecutive incomparable keys. Move the desired first
key to the front and continue on the rest. Equation (1) makes each
swap free of change. Thus g has precisely the specified shifted
increments. It is monotone and submodular. To see the latter,
append the elements of A−B in a legal order to A∩B and to B.
Condition 1 makes the gain on the first path at least as large.

Use bᵢ symmetric copies per key. Writing E(I) for the copies
belonging to I, use rank

    r(Y) = min over ideals I of g(I) + |Y − E(I)|.

As in [symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies),
the minimisation preserves submodularity by meet and join, and
the visible increments are zero or one. For an ideal J we have
r(E(J)) = g(J). Indeed g(J) ≤ g(I∪J) ≤ g(I) + Σ_{i∈J−I} bᵢ
for every I, and J itself attains equality in the minimum. This
also covers bᵢ = 0. Solve this matroid to recover the h labels
of the true path, restoring the subtracted constants.

For each key use the smallest and largest dᵢ with its returned
label as the endpoints of a count interval. In the symmetric
copy matroid of **f**, contract up to each lower endpoint and
delete beyond each upper endpoint. These decisions are correct
since greedy takes a prefix of each group. The remaining minor
has size at most Σ eᵢ. Solve it and lift. The exact counts
[decode the original basis](COUNT_REPAIR.md#from-counts-to-answers)
using only public tie costs. This proves (2).

## A quarter step suffices

If every dᵢ(S) is strictly within q/4 of zᵢ + qℤ, nearest
rounding passes (1). The original totals agree on the two paths.
The offsets cancel. The rounded totals multiplied by q differ by
strictly less than q, so they coincide.

The strict bound is sharp for this rule. Use two groups of sizes
3 and 5, with two parallel pairs across them and all remaining
labels coloops. Their first marginals are 3 and 5, their last
marginals 1 and 3. At q = 4 with zero offsets all distances
are one. The two rounded path totals are 2 and 1. No rounding
tie occurs. This example does not rule out different offsets.

Here is a consequence with **no grid given in advance**. Put
Q = ⌈√(v/m)⌉. Suppose that after subtracting one integer offset
per key, all legal marginals together take at most k different
residues modulo Q. There is a deterministic reduction of volume
O(5^k √(mv)). For each residue divide it by Q. Take the vectors
of fractional parts of the multiples 0 through 5^k of this
k-vector, and partition the unit cube into 5^k equal boxes.
Two vectors in a box give a positive difference t ≤ 5^k of
multipliers taking every coordinate within 1/5 of an integer.
Use q = Q/t, or solve directly if t > Q. In the latter case
v ≤ 5^k √(mv). In particular k can grow as a small constant
times log(v/m) and still yield a power saving. This allows
arbitrarily many distinct marginal values per key.

## Failures covered by low rank

For nearest rounding on the full Boolean lattice draw an edge ij
if (1) fails in **any** context. Choose a vertex cover K and write
r = f(K). Delete the groups in K. No failed square remains on
the restriction. The same argument works with P if K is an
upper ideal, since the retained ideals are then original ideals.
More generally one can test the restricted problem directly with
the induced precedence order.

Solve the restriction as above. Predict all deleted labels lose.
The prediction differs from truth in at most 2r bits. Indeed at
most r winners are restored and winners on the retained labels
can only disappear. The total rank cannot decrease on restoration.
This argument also works for the actual labelled matroid, so we
need no assumptions about ties outside K.

Use [one repair square](SQUARE_REPAIR.md#four-corners) at rate
p = √(r/v) for r > 0, or round up to a dyadic rate at most one.
Its expected additional volume is at most 2pv + 4r/p, hence
O(√(vr)). The constantly many filters together cost expected
O(m log₂(2+v/m)) extra comparisons by batched set maxima on
the m keys, with within-key ties resolved publicly. If r = 0
skip repair. In particular r = O(m) suffices for the square-root
bound. One may also apply the entire test to the reversed dual.

## Decode with the entire answer

One can reduce the second bill further. Enumerate all legal listings
giving exactly the observed **vector** of labels. For each key take
the range of its f marginal over those listings. The sum of these
ranges replaces Σ eᵢ, and can depend on the first answer.

For example suppose each legal square changes either marginal
by at most λ ≥ 1. Label every step at zero-based position j by
⌊(m−1−j)/L⌋ for an integer block length L. This integrates since
the sequence depends only on position and is nonincreasing.
The first call costs at most m²/L. It reveals each position block
as a set. For a given key the possible predecessor sets agree
outside its block. Pass between two such ideals via their intersection,
removing and adding one key at a time in legal order. The given key
remains available throughout, since all its predecessors are in
both ideals. The total number of changes is less than L. Hence
the second call costs at most mλL. Taking L near √(m/λ) gives
O(m√(mλ)) volume for λ ≤ m, meeting the square-root target
whenever v ≥ m²λ. Sorting can already be cheaper than this target
in comparisons. This example illustrates the difference in the
two volume tests.

## The limit of a single scale

An absolute bound C for the following question would suffice to
transfer a linear ordinary solver to the square-root repeated-key
bound. Given a monotone submodular function with rational values
on the Boolean lattice, can one choose integer edge labels satisfying
1 and (1) within C of every marginal? Apply this to f/q. Then
bᵢ ≤ aᵢ/q + 2C and eᵢ ≤ 2Cq. [A star](../lower-bounds/STAR_GRID.md) rules this out even with
arbitrary shifts at each key. The stronger bipartite example there
rules out paying for the sum of worst errors across keys at any
single scale. Achieving the target by the whole-vector test instead
would settle the converse question in [key windows](../boundaries/KEY_WINDOW.md).
It would **not by itself** give linear comparisons on ordinary
matroids, since at v = m there is no guaranteed saving.

[Lean](../../LinearMatroid/GridRank.lean) proves the strict quarter
test, monotonicity of the rounded values and path independence
under permutations for commuting updates satisfying the square
law. The latter applies to the Boolean lattice by giving repeated
insertions zero cost. The extension to legal listings, reduction
and volume analyses are written arguments.
