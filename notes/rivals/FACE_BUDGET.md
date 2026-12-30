# A uniform reference basis prices an ordered split

[Common bases for several hidden orders](../prediction/FACE_SURVIVAL.md) give a decision test via the survival probability of an adaptive sequence of price splits.

Consider a known matroid M on n labels, rank r, and put
s = min(r,n−r). An ordered partition Π gives a direct sum N of
slices. On each block contract the preceding blocks and restrict
to the current one. Write b(M) for the number of bases and use
natural logarithms. Define the loss of the split by

    L(Π) = ln b(M) − ∑ⱼ ln b(slice j) = ln(b(M)/b(N)).

Each basis of N is a basis of M. Indeed, successively adjoining
the chosen sets gives a basis of every block prefix. Conversely,
these prefix equalities characterise the bases of N. Thus L ≥ 0.

Draw B **uniformly among bases**, independently of the split.
Unweighted computation is free. The following statistic has three
equivalent descriptions:

1. D(B) = r − r_N(B).
2. The fewest exchanges to turn B into a basis of N.
3. The maximum directional disagreement between splitting and
   releasing from B, over **all** release sets simultaneously.

**Theorem.** For s > 0,

    2 (E D(B))² / s ≤ L(Π).                                    (1)

If s = 0 the defect vanishes. The expectation in (1) is computable
from the unweighted ordered partition. No sampling or comparison
of the weights in B is required. The result allows arbitrarily
many slices. It also bounds the effect of choosing the split
adaptively, as detailed below.

## The release interpretation

A largest N-independent subset of B extends to an N-basis. This
gives exactly the stated distance, since no N-basis can keep more
labels. Exchange distance here counts replaced elements, or half
the symmetric difference. One may also realise the distance
through bases of M by basis exchange.

Take C ⊆ B ⊆ U, meaning contract C, delete outside U and optimise
on U − C. Equivalently release U − C and freeze the rest to B.
Use any order respecting the partition. Compare the free answers
F in M and H in N. Local contractions need not be independent.
With d(Z) = r_M(Z) − r_N(Z), the [release inequality](RELEASE_GAP.md)
gives

    |H − F| ≤ d(C) ≤ D(B),      |F − H| ≤ d(U) ≤ D(B).

Indeed r_N(B) ≤ r_N(C) + |B−C| and r_N(U) ≥ r_N(B). The first
inequality of each chain uses that the blocks are consecutive in
the optimisation order. Both directional maxima equal D(B).
For C empty and U = B the answers are B and a subset of size
r_N(B). For C = B and U the full ground set they are empty and
a set of size r−r_N(B). These are **free answers**, without
adjoining the frozen elements.

Thus the release can be chosen after looking at the order, B and
all candidate releases. There is no union bound or independence
requirement on release coins. For two blocks with first block A,
D(B) is simply r_M(A) − |A ∩ B|, so its mean is the slack of A
at the centroid of the basis polytope's vertices.

## Concentration and counting

Here is a derivation of the concentration estimate used in (1).
We use [Cryan, Guo and Mousa, Lemma 11](https://homepages.inf.ed.ac.uk/hguo/papers/Log-Sob-matroid.pdf#page=11)
on entropy contraction under deletion of a uniform element of a
uniform basis. For rank one the deletion is constant. Work on the
dual if necessary, using complementary bases, so the rank is s.

Let f change by at most one under a basis exchange. For g positive
write Ent(g) = E[g ln g] − E[g] ln E[g]. Let J be the result of
deleting a uniform member. The cited inequality bounds
Ent(E[g | J]) by (1−1/s) Ent(g), so the entropy chain rule gives

    Ent(g) ≤ s E Ent(g | J).

Given J all possible completions differ by at most one exchange.
Consequently f has range at most one there. With g = exp(λf)
we have Ent(g | J) ≤ (λ²/8) E[g | J]. Indeed the conditional log
moment generating function h has second derivative at most 1/4,
the variance bound on any unit interval under any exponential tilt.
Integrate u h''(u) from zero to λ to bound λh'(λ)−h(λ).
For the unconditional log moment generating function H this gives
λH'(λ)−H(λ) ≤ sλ²/8. Integrating the derivative of H(λ)/λ for
positive λ and also applying the argument to −f yields

    ln E exp(λ(f−E f)) ≤ sλ²/8.                                (2)

Now D is exchange-Lipschitz since one replacement changes rank by
at most one. The same holds on complements. The event D = 0 has
probability exactly b(N)/b(M). Apply (2) with λ = −4 E D/s and
keep just that event to get (1).

## If the split depends on the reference basis

Let B still be marginally uniform. The partition Π can now use B,
the input order, private coins or any side information. For a realised
partition π write μ_π for the mean defect under a **fresh** uniform
basis, ν_π for the actual conditional law of B and K_π for its
relative entropy from uniform in nats. Then

    E[D(B) | Π=π] ≤ μ_π + √(s K_π/2)
                   ≤ √(s L(π)/2) + √(s K_π/2).

For the first inequality use (2) for the fixed π and Jensen under
ν_π on the exponential divided by its likelihood ratio. This gives
λ(E_ν D−μ_π) ≤ K_π + sλ²/8, then optimise over positive λ.
Averaging gives

    E D(B) ≤ √(s E L/2) + √(s I(B;Π)/2).                       (3)

The information term matters. In a uniform half-rank matroid one
could deliberately put the complement of B first. The fresh
reference would then have half the defect of the chosen one.

## Paying for recursion

An **exact** ordered split needs only certify that the true optimum
belongs to N. The blocks need not be weight intervals. In that case
the optimum of N using the original weights is the same, by inclusion
of basis families. The release interpretation for such a split uses
a hypothetical order respecting it, not arbitrary interleavings.

Suppose on each nonsingleton input we can find such a split into
j ≥ 2 nonempty blocks with expected comparisons at most

    a E [ j−1 + 2 μ_Π²/s ]                                    (4)

for an absolute a. Use zero for the last term at s = 0. Then we
have an exact expected linear algorithm. In fact we can replace
2 μ_Π²/s by the potentially larger L(Π). The potential

    n−1 + ln b(M)

drops by exactly j−1 + L at each split, and starts below 2n.
Apply induction with fresh coins in the children. This permits
small gains at many different scales. For example an exact binary
split with μ of order √(sn') pays for order n' comparisons.

## What a counterexample would have to preserve

If the general conjecture fails, use the
[hard-prior construction](HARD_SPLITS.md) with one more statistic
ln b(M)/n of coefficient one. It lies in [0,1]. Restrict its split
conclusions to ordered slices. The statistic has total drift exactly
−E L, so the same tangent calculation gives E L = o(n) for **every**
cheap ordered split whose assembled answer has o(n) expected errors.
The same holds for costs o(Rn) on the record sequence of rate R.
The bounded extra statistic increases the ceiling constant by two.
This is compatible with the statistics in [release gap](RELEASE_GAP.md).

Consequently on these priors every cheap partition into weight
intervals satisfies

    E max_{C ⊆ B ⊆ U} |F △ H| = o(n)

for a uniform reference B, even if the choice of partition discloses
o(n) bits about B. Apply (3) and |F △ H| ≤ 2D(B). In particular
one may choose among exp(o(n)) candidate interval partitions
depending on the order, using B to select the worst, provided B is
independent of the order and candidate list and the selected
partition is cheaply obtainable. The index costs o(n) bits even
though the partition itself could have high entropy.

This replaces independent release probabilities by an adversarial
choice of the entire release set. It does not give the same guarantee
for an arbitrary fixed reference basis. Nor have we shown that a
split with sufficient loss can always be located cheaply.

## Why not count improving exchanges instead?

Let A and its complement each have 2m labels with upper quotas m and
m+1, and impose total rank 2m. Put A first. A uniform basis has
D = 1 with probability m²/(m²+(m+1)²), otherwise zero, by the
binomial counts. Then L < ln 2. When D = 1, every one of the m+1
chosen labels outside A exchanges with every one of the m+1 missing
labels inside. Thus even a linear improving matching can coexist
with a bounded loss. Rank is important in this argument.

[Lean](../../LinearMatroid/FaceBudget.lean) checks the two rank bounds
underlying the simultaneous release estimate and the algebraic
entropy and recursion charges. The probabilistic argument, the use
of the published contraction lemma and the record construction
are written mathematics.

[The finite check](../../scripts/check_face_budget.py) enumerates all 70,844
reference and release combinations across 42 binary and Vámos
splits. It checks both exact directional maxima, the basis product
and inequality (1).
