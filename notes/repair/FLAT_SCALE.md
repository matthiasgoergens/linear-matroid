# Rounding directly on the lattice of cyclic flats

[Flat-price rigidity](../lower-bounds/FLAT_RIGIDITY.md) shows why independently rounding terms can be costly even after lifting these prices.

[Colouring lattice chains](LATTICE_COLOUR.md#a-grouped-matroid-consequence) gives a polynomial height charge for halving under additional orientation and price conditions.

The [rank ladder](RANK_LADDER.md) pays for a sum of terms before
minimising out hidden variables. Here a hidden state can have its
**own arbitrary integer price**. The number of states need never
enter the bound. Instead we charge the height of their lattice and
how many groups a single state can split.

Give v labels of a matroid m distinct keys with multiplicities aᵢ.
Write h for the height of its cyclic flats (strict steps) and s for
the largest number of keys partly but not wholly present in any
one cyclic flat. Set

    K = 8s+2,     L = m+1+K·2^h.

**Theorem.** For L ≤ v, k ≥ 1 sequential ordinary matroid calls
of total volume O(k L ⌈(v/L)^(1/k)⌉) suffice for exact recovery,
deterministically and without other comparisons. Take a direct
solve whenever cheaper. If h is bounded we get two calls of total
volume O(√(mv)), or O(m log₂(2+v/m)) volume over logarithmically
many calls. The same conclusions hold when s = 0 and 2^h = O(m).

In particular [approximate halving](HALF_COUNTS.md) with a **single**
integer submodular function works on every order with error O(L).
For halving alone we do not need the dual construction. This is a
structural bound on solver input, not an improvement to the comparison
bound for ordinary bounded-height matroids. Compare
[median repair](../sampling/MEDIAN_REPAIR.md).

## A more general lattice

Let Z range over a finite lattice of height h. Suppose the grouped
rank on key sets X has the form

    F(X) = min_Z C(X,Z),     C(X,Z) = r(Z) + Σ_{i in X} dᵢ(Z),

where C is jointly integer submodular and 0 ≤ dᵢ(Z) ≤ aᵢ.
Each dᵢ is nonincreasing. Use s = max_Z #{i : 0 < dᵢ(Z) < aᵢ}.

For cyclic flats take their ranks and the counts of copies outside
the flat. The [cyclic formula](../projections/LATTICE_PILOT.md)
gives equality. Indeed the cyclic part of the closure of the input
attains the minimum. At fixed visible X the rank slack of two flats
covers all elements removed in taking the cyclic part of their
intersection, since those elements are coloops there. Extra labels
in the closure of their union only help. This proves submodularity
at fixed X. Joint submodularity follows since labels present in
only one input have weakly smaller outside count on the join.
The lattice need not be closed under literal intersection or union.

One may first take [symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
of F itself. Then s = 0. A flat which contains one copy and omits
another has the included copy as a coloop of its restriction.
Otherwise a circuit through that copy would span the omitted one
by symmetry. Thus no cyclic flat splits a group. Use whichever
height and split bound is better. The height can still reach m.

## Upper estimates

Choose an integer potential φ on the lattice increasing by at least
one on strict inclusions, with submodularity slack at least one on
incomparable pairs. For instance use

    φ(Z) = −2^c(Z),

where c(Z) counts strict steps in a longest chain above Z. For
incomparable Z,W the meet has strictly larger coheight than either,
so its power of two covers their sum. The join supplies the extra
unit. We can replace 2^h in L by any common upper bound on the
oscillations of such potentials on the lattice and its reverse.

For example if the lattice admits a strictly increasing integer
valuation w from 0 to H (equality in the submodularity identity),
both oscillations can be bounded by H(H+1)/2. Take
φ = (H+1)w − w(w+1)/2. Its steps are positive. On incomparable
pairs with w increments a,b from their meet, the join has increment
a+b and the slack is ab ≥ 1. Use H−w on the reverse lattice.
This gives a quadratic bound in h for a graded modular lattice
using its height valuation. It does not require distributivity.

At positive integer mesh q write [b]q for rounding down to a multiple
of q and let t₁ = 0, t_q = q for q > 1. Use the joint objective

    C_q(X,Z) = [r(Z)]q + K t_q φ(Z)
               + Σ_{i in X} ([dᵢ(Z)]q + q−1).

The added q−1 is a public modular shift. After removing it all values
are multiples of q. At q = 1 this is C.

**Submodularity.** Fix incomparable Z,W with meet I and join J.
The worst slack over common visible sets before rounding is

    r(Z)+r(W)−r(I)−r(J)
      + Σᵢ min(0, dᵢ(Z)+dᵢ(W)−dᵢ(I)−dᵢ(J)) ≥ 0.

Rounding r down loses at most 2(q−1). If all four counts at i are
zero or full, the four values are multiplied by one common factor
in [0,1], so the minimum with zero cannot decrease. At most 4s
other indices occur. Their losses are at most 2(q−1) each.
Thus the potential covers everything. Comparable pairs have zero
slack at fixed X. The new coefficients remain nonincreasing, so
this again implies joint submodularity.

**Nesting.** If p divides q, put δ = q−p. Each residue b−[b]q
exceeds its mesh-p counterpart by between zero and δ. In C_q−C_p
the visible coefficients are therefore in [0,δ]. At a strict
increase Z to W, the change of the rounded intercept difference
is at least −δ before the potential. Coefficient differences at
indices unsplit in both states cannot fall, since at d = 0 the
difference is δ, its maximum. At most 2s others can fall, each
by at most δ. The potential term increases by at least Kδ.
Hence C_q−C_p is nondecreasing jointly.

Write U_q for the minimum over Z. The
[projection inequality](RANK_LADDER.md#why-the-rounded-gradients-are-ordered)
uses only meet and join. Thus all greedy increments satisfy

    ΔF ≤ ΔU_p ≤ ΔU_q.

The total increase from F to U_q along any order is at most qL.
It telescopes to an endpoint difference bounded by the oscillation
of C_q−C, at most q−1 from the intercept rounding, m(q−1) from
visible coefficients and Kq times the potential oscillation.
In particular at mesh two the integer function
(U₂(X)−|X|)/2 has doubled increments within 2L+m total error.

## Dualise and refine

For F*(X) = a(X) + F(E−X) − F(E), reverse the lattice. Its new
intercept is r(Z)+Σᵢ dᵢ(Z)−F(E), its coefficients aᵢ−dᵢ(Z).
This follows by substitution and preserves joint submodularity by
reversing both lattices. Height and split count are unchanged.
Apply the upper construction to F* in reverse key order. Subtract
the returned vector from a to obtain lower estimates for ΔF.
At mesh q the two estimates have total gap at most 2qL. Neither
side needs to be in the original count range.

To compute each upper vector remove the known shift q−1 at each key,
normalise the empty value and divide by q. The resulting integer
submodular function is monotone with marginals at most ⌊aᵢ/q⌋
by testing a minimiser at the smaller prefix. Use symmetric copies
and simulate the reversed order for the dual by reversing the
comparison result. For a **single ordinary call** with both sides
in the same order, instead take the matroid dual of the reverse-order
task and complement its basis. Reverse its internal tie order as well.
The two components now use the same order and can be summed directly.

At the first mesh the two sides cost at most 2v/q copies. Refining
q to p=q/t, each new count is constrained by the previous interval
after translating its public offset and, on the dual side, reflecting
about aᵢ. A real interval of length w contains grid indices of range
at most w/p. The actual index exists, so we may contract the prefix
up to the smallest possible index and delete beyond the largest.
The two tasks together cost at most 4tL. Use meshes t^(k−1) down
to one with t = ⌈(v/L)^(1/k)⌉, just as in the rank ladder.
The final counts determine the original basis by public tie costs.

[Lean](../../LinearMatroid/FlatScale.lean) checks the residue rule,
exponential potential inequalities, intact and split contributions
and index rescaling. [Projection](../../LinearMatroid/RankLadder.lean)
checks the minimisation inequalities. The full lattice and algorithmic
arguments are written proofs.

[Finite checks](../../scripts/check_flat_scale.py) test all 1,020
four-label matroid and group partition combinations, including 693
where some flat splits a group. They check the original formula,
submodularity of the projected tables and nesting at meshes 1, 2
and 4. They do not execute the recursive algorithm.
