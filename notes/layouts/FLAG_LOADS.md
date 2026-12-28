# A public scan from the sizes of hidden groups

[Selection on uniform slices](UNIFORM_FLAGS.md) allows hidden
blocks of arbitrary rank. An unweighted search chooses the public
blocks, which may differ from the hidden ones.

The [single-density test](LOSER_COVER.md) can fail when different
parts of the matroid have different densities. Here is a replacement
using **one number per rank**. The parts can interact. Remove loops
for free, use strict cheap-first priorities, and let G denote the true
minimum basis. All unweighted search is free.

Order the members of G in **any** way. With each member group all
losers newly spanned when it is added. Count the member itself too.
If the sizes are a₁,…,aᵣ, write

    H = max over i (sum of the i largest sizes − sum of the first i sizes).

**Theorem.** Without the basis, the groups, their order or H, exact
optimisation costs expected O(n · 13^(2H+1)) weight comparisons.
One may take the best ordering of G for the analysis. In particular
bounded H gives linear comparisons even for unbounded group sizes.
When H = 0, taking just the cheapest member of each of a publicly
constructed set of groups works under the promise. A verification
step allows use without a promise.

In the actual weight order, each nonbasis label joins its latest
exchangeable winner by the fundamental circuit test. Permuting the
winners for this analysis moves each loser to the last member of
its support in the new order. No sorting of the winners is required.

## The algorithm

Write r(X) for rank. A complete flag is a nested sequence of flats
F₀,…,Fᵣ with r(Fᵢ) = i. Every ordered basis produces such a flag by
closing prefixes, and any flag can be obtained this way by choosing
one element from each successive difference.

1. Compute mᵢ, the largest cardinality of a set of rank i. Pick a
   public flag minimising C = maxᵢ (mᵢ − |Fᵢ|). Exhaustive search
   or a bottleneck path in the inclusion graph of adjacent ranks
   suffices. No weight comparisons are made.
2. List the successive differences of that flag in order, breaking
   ties arbitrarily. Run the [audited depth scan](DEPTH_SCAN.md)
   in this layout. Its cost on the actual input is expected O(n · 13^d),
   where d is the maximum of r(X) − |G ∩ X| over layout prefixes X.

Here is a possibly stronger bound. Put L = E − G, and define

    ℓᵢ = max over r(X) = i of |L ∩ X|,
    D = maxᵢ (i + ℓᵢ − mᵢ).

The two maxima defining mᵢ and ℓᵢ can be attained at different sets.
Only the first is used by the algorithm. Then

    d ≤ 1 + C + D,        C ≤ H,        D ≤ H.

Indeed the deficit at Fᵢ equals i + |L ∩ Fᵢ| − |Fᵢ|, at most C+D.
Between consecutive flats rank can grow by only one and the number
of winners never decreases. This handles even an enormous parallel
class without charging for its size in the exponent.

## Why the hidden groups work

**Every partial transversal of the hidden groups is independent.**
Read its labels in group order. Each raises rank even over the union
of all previous groups, by the definition of being newly spanned.
Thus a rank-i set meets at most i groups. In particular, writing Tᵢ
for the sum of the i largest sizes,

    sum of the first i sizes ≤ mᵢ ≤ Tᵢ,
    ℓᵢ ≤ Tᵢ − i.

For the last inequality each group contributes at most its size minus
one in losers, and one may pad to i groups since all loads are
nonnegative. The hidden flag itself now witnesses C ≤ H. Substitution
gives D ≤ H. The public search need never identify that flag.

When H = 0 every public boundary is tight at G. G takes one member
per public group. Replacing it by any other group member preserves
a transversal and hence a basis, so it must be the cheapest. For a
promise-free version verify the resulting basis by batched fundamental
circuit maxima in expected O(n) comparisons, falling back to the scan
if necessary.

For comparison, if a slope λ in the earlier test costs c and e,
then i+ℓᵢ ≤ (1+λ)i+e. Closing the rank-i prefixes of a layout
witnessing c gives nested flats of size at least (1+λ)i−c
(use the first prefix reaching each rank). Thus C,D ≤ c+e. The
new bounded-parameter criterion includes the earlier one.

## A connected separation

In binary dimension 2m use a group at each coordinate i. Include eᵢ
and eᵢ+eᵢ₋₁, taking e₀ = 0. Include two more copies of eᵢ for
i ≤ m. The consecutive triangles and parallel copies connect the
matroid. Put one unit vector per coordinate first in the weight order.
These winners in coordinate order give m groups of size four followed
by m of size two. Thus H = 0. In contrast the whole ground gives
c(λ) ≥ 2m(λ−2) and the first m coordinates give e(λ) ≥ m(3−λ).
Every single slope has maximum cost at least 2m/3. This separates
the tests, without claiming that this family is computationally hard.

## Why choosing a largest parallel class greedily needs care

Even H = 1 permits **unbounded** scan depth with unfortunate ties.
In binary dimension 4m use early unit vectors u₁,…,u₃ₘ and all
adjacent sums uᵢ+uᵢ₊₁. For j = 1,…,m use another unit vⱼ and

    wⱼ = vⱼ + u₃ⱼ₋₂ + u₃ⱼ₋₁ + u₃ⱼ.

Make all the u's and w's cheaper than everything else. They form a
triangular basis. In that order the first group has size one and
every subsequent group has size two, so H = 1.

Try building the public flag by repeatedly contracting a largest
parallel class. Taking all v's first is legal. After any prefix of
these contractions the corresponding w's become disjoint triples
of early coordinates. The remaining columns are distinct and
nonzero, so every class is a singleton. After m steps the chosen
flat has rank m and contains no winner. This is a failure of the
layout rule, with no lower bound on other algorithms.

A limitation of the theorem itself is the balanced uniform matroid
of rank r. There the first r−1 groups are singletons and the last
has size r+1. Both H and D grow linearly although selection is cheap.

## Checks

[Lean](../../LinearMatroid/FlagLoads.lean) proves the group incidence
bound from rank axioms, charging losers to the groups met, the
transfer given the size inequalities, and the between-boundary
estimate. The extremal flag argument, examples and composition
with the scan are written proofs. [The checker](../../scripts/check_flag_loads.py)
tests all 28,272 ordered bases across the 512 matrices [I₃ | A]
over the binary field and the two example constructions.
