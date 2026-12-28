# Cutting through predictable winner bits

Here is a test that applies even with identical marginal probabilities,
identical entropy densities on both sides, and arbitrarily dependent
winner bits. Use the [hard sequence](HARD_SPLITS.md), with minimum
basis G, membership probabilities p and size n. Regard sets as binary
vectors. A cut is A followed by B = E − A.

**If a matching across the cut has Ω(n) pairs with absolute winner
covariance bounded away from zero, parts 1 and 2 hold. Part 3 holds for any number of such pairs.**

1. Both slacks r(A) − p(A) and r(B) − p(B) are Ω(n).
2. Any [one-way projection](PROJECTION_CHANNEL.md) from A to B
   has Ω(n) expected first-answer error, and likewise from B to A.
   This allows *any* prior-dependent distribution of the first
   matroid on A independent of the real order. If a projection law
   meets the concentration and small D,a hypotheses there, its
   incompatible order array follows in the corresponding direction.
3. For any fixed matching of such pairs on the ground set, their
   total distance in the real order is o(n²) in expectation.
   Even the maximum number simultaneously straddling a gap is
   o(n) in expectation.

For example consider n/2 complementary fair pairs of winner bits.
Splitting one endpoint from each gives two identically distributed
vectors of the same entropy. On hard instances this would be an
expensive cut in **both** directions. The conclusion uses no
independence between pairs. Of course those pairs also have
one winner each, so one might try exploiting the order geometry
in part 3 directly.

## The more general prediction test

Allow a preparation transcript T costing expected O(n) comparisons.
For now keep A fixed. Choose a matroid on A from T, solve it to
obtain U, then choose a matroid on B given T,U and solve it to
obtain W. Use the real comparisons within each side. Suppose

    k = E (|U △ Y| + |W △ Z|) = o(n),    Y = G ∩ A, Z = G ∩ B.

Before the second solve let qᵢ = E[Wᵢ | T,U] for i in B. Then

    s = Σ_{i∈B} E (qᵢ − pᵢ)² = o(n).

Indeed the [sequential calculation](PROJECTION_CHANNEL.md#why-sequential-solves-are-allowed)
works for any cheap T with H(U,W | T) ≤ H(G) + n H₂(k/n).
The variance term in the record calculation pays for squared
movement from the unconditional predicted marginals. Replacing
them by p costs at most k in the sum by the tower identity.

Consider *any* family of functions fᵢ of the first answer in [−1,1],
allowed to depend on T. Suppose for all inputs u,y and transcripts

    Σ_{i∈B} |fᵢ(u) − fᵢ(y)| ≤ L |u △ y|.

Then

    Σ_{i∈B} E [(Zᵢ − pᵢ) fᵢ(Y)] ≤ max(1,L) k + √(|B| s).         (1)

Replace Z by W at cost at most E |W △ Z|. Replacing the tests by
fᵢ(U) costs at most L E |U △ Y|. Now fᵢ(U) is known before solving the second
block, so replace Wᵢ by qᵢ inside the expectation and use
Cauchy–Schwarz. In particular the bound is sublinear for fixed L.
For a matching use the partner bit with the sign of its covariance
and zero on unmatched labels. This gives the sum of absolute
covariances with L = 1. More generally the tests can be arbitrary
Boolean functions of overlapping sets of bits, provided each input
bit occurs in boundedly many tests. The sets need not be small.

For part 1, solve the restriction to A and the contraction by A.
The first answer contains Y and the second is contained in Z by
diminishing returns, so k = 2(r(A) − p(A)). A sublinear slack
on any subsequence would contradict (1). Reverse the argument
for B. For part 2 choose the second problem by contracting U and
deleting A − U. [Sensitivity](CONTEXT_TRANSFER.md) bounds k by
twice the first error. The argument works with either side first.

## From a deterministic rank inequality to order geometry

Fix τ > 0. For **every** sequence of sets A with r(A) − p(A) = o(n),
the largest matching across A with |Cov(Gᵢ,Gⱼ)| ≥ τ has size o(n).
Equivalently for each δ > 0 there is ε > 0 such that eventually
every cut with at least δn such disjoint edges has slack ≥ εn.
Otherwise take a diagonal subsequence in part 1. The assertion
is simultaneous and only involves the prior and unweighted ranks.

For a fixed integer m take prefixes at the m-quantiles of the
actual order. Each is learnable in O(n) comparisons. At a revealed
prefix P, r(P) = |G ∩ P|, so

    E [r(P) − p(P)] ≤ Σᵢ E |Pr[i ∈ G | transcript] − pᵢ| = o(n)

by the cheap-transcript movement bound. Hence with probability
tending to one each of these finitely many cuts has fewer than
δn disjoint edges of the indicated type. Moving a cut by one
label changes its maximum matching size by at most one. Thus the
expected maximum over **all** prefixes is at most
δn + ⌈n/m⌉ + o(n). Let δ decrease and m increase. This proves
part 3, even for a matching chosen after seeing the real order,
by summing over gaps. The covariance graph remains the original
one throughout. There is no claim of a bounded number of intervening
labels per pair.

The estimates allow correlated pairs to remain together at every
cheap scale. They do not yet give a procedure for deciding which
member wins in such a pair. [PredictiveCut.lean](../../LinearMatroid/PredictiveCut.lean)
checks the signed transfer and quadratic movement inequalities.
Conditioning, asymptotics and the matching argument are written proofs.
