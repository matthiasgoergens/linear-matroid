# One sample distinguishes a large menu of representable bases

**Update.** [Growing conflicts](GROWING_CONFLICTS.md) give one
deterministic sample on arbitrary matroids for every fixed α < 1
and log₂ L ≤ n^α. The [older random sample](../sampling/SHARED_SAMPLE.md)
already allows larger lists when the input is fixed before sampling.
The distinct contribution here is simultaneous separation for all
orders by one common sample.


Let M be representable over any field. We are given an arbitrary
list of L ≥ 2 possible minimum bases on n labels. It need not be
derived from a comparison history. The algorithm only needs the
matroid, not its representation. All logs below are base two.
As usual ties are resolved by ID.

**Theorem.** Write P = b(1+log b), b = 1+log(1+log n).
If the list contains the optimum and

    log L = O(√(n/P) / log⁴(2n)),

we find the exact optimum in expected O(n) comparisons on every
such order. In particular L may be exp(n^α) for any fixed α < 1/2.
The algorithm is always correct even if the list misses. Its
running cost guarantee then depends on the prediction error.

This includes the [affine menu](FAR_HALVING.md) with arbitrary
realising orders. It has at most 2^(m²+m) members on n = 2^m
labels. A single comparison can refute very little there. We will
sort a **single common sample** and charge it only once for the
entire family.

## A packing of short conflicts

For bases B,D set d = |B ∖ D| ≥ 1. Contract the intersection and
restrict to the symmetric difference. Write X = B ∖ D, Y = D ∖ B.
These are disjoint bases of the resulting rank-d matroid. Orient
an edge x → y for a feasible exchange removing x from X and adding
y. Use y → x for an exchange out of Y. These are exactly the
corresponding original exchange tests. An optimal B requires all
arrows of the first kind to increase in weight, and an optimal D
requires the same of the second kind.

**Lemma.** Any maximal vertex-disjoint packing of directed cycles
of lengths two and four has size k with

    d ≤ 2k + 4k².

In particular k ≥ √(d/6). Each cycle is a conflict. Its internal
relative order rules out one or both candidates.

**Proof.** In coordinates X, the Y columns form an invertible d by d
matrix A. The two arrow sets are the nonzero entries of A and
A⁻¹, respectively. Remove the packed vertices, t ≤ 2k on each side.
Let I be the surviving X indices, J the surviving Y indices, K the
removed Y indices. Form the |I| by |I| matrix

    F = A[I,K] A⁻¹[K,I] = Id − A[I,J] A⁻¹[J,I].

Its diagonal is one. A nonzero summand in the subtracted diagonal
would be a surviving two-cycle. If Fᵢⱼ and Fⱼᵢ are both nonzero
for distinct i,j, the second expression supplies surviving paths
i → y → j and j → z → i. Equal intermediaries give a two-cycle,
distinct ones a four-cycle. Both contradict maximality.

Consequently the entrywise product of F with its transpose is the
identity. It has rank at most t². Indeed write F = UV with t inner
coordinates. The product has a factorisation with row i given by

    (Uᵢₐ Vᵦᵢ) indexed by (a,b) in K × K

and column j given by (Vₐⱼ Uⱼᵦ) in the same order. Thus d−t ≤ t²,
proving the lemma. This argument also works in characteristic two.

## The shared experiment

Pick a distance threshold 1 ≤ D₀ ≤ n. In each pair at distance
d ≥ D₀ fix such a packing. Include each label independently with
probability

    p = min(1, (√(6/D₀) ln(4L²))^(1/4)),

where ln is the natural logarithm. When p < 1, a fixed packing is
missed with probability at most

    (1−p⁴)^k ≤ exp(−p⁴√(D₀/6)) ≤ 1/(4L²).

Disjointness is needed only *within* each packing. By the union
bound and Markov's inequality a sample of size at most 2pn hits
all packings, where a hit means containing an entire cycle. For
p = 1 take everything. Find such a sample by unweighted search.
No random seed or representation is needed.

Sort the sample. Discard every candidate with a violated exchange
whose endpoints were both sampled. A true candidate always survives,
and every two survivors have distance less than D₀. If none survive
predict any basis. Otherwise predict any survivor. Use
[prediction repair](../repair/REPAIR_FRONTIER.md) on the original instance.
On covered orders the comparison cost in expectation is

    O(n + pn log(2n) + D₀ P).

Take D₀ = ceil(n/P) for the theorem. With D₀ = 1 the sample itself
identifies any listed optimum, though this choice gives no saving.

## Implication for a possible counterexample to linearity

For representable matroids, the [posterior reduction](POSTERIOR.md)
and its hard-prior argument apply within the class since minors
and duals remain representable. On a sequence of priors with
V > n/192 and learning rate tending to zero, no list of the above
size can have probability bounded below. This holds even for lists
produced adaptively in expected O(n) comparisons. Otherwise run
the sample and repair, cutting off the whole experiment at a
sufficiently large constant times n. Its probability of finishing
with the exact answer stays bounded below by Markov applied to the
generation cost and to repair on covered inputs. Each such leaf
earns at least V²/n in squared marginal movement as in
[rare scales](RARE_SCALE.md). This contradicts the vanishing rate.

Representability enters only in the packing lemma. For arbitrary
matroids the same sample argument works with any guaranteed number
of disjoint short conflicts. It remains to determine how many are
forced without a linear representation.

[Six-label conflicts](UNIVERSAL_CONFLICTS.md) give a weaker
superpolynomial menu bound without any representability assumption.
