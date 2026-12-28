# A single hole defeats cheap splitting

The [rank split](RANK_SPLIT.md) argument pays for the disagreements
inside leaves. Can we always get down to identical minors or leaves
whose size is proportional to their disagreement, at total price O(k)
after removing k labels?

**No, even over the rationals and for k = 1.** In the family below
the two root answers disagree on exactly one label for every common
order. Every tree of total price p < ⌊d/8⌋ has a leaf V with

    |V| ≥ 2d − 1 − p,       1 ≤ D(V) ≤ 1 + p.

Yet **every surviving cross pair is a valid inversion and an exchange
at both bases**. This separates the proposed stopping rule from the
matching problem. There is a useful additional stopping rule.

## Stop at dense exchanges

In any leaf, let X,Y be the complementary reference bases of its
two local matroids A,B. Suppose every outsider at X can replace all
but at most s members of X, and likewise at Y. Keep pairs legal at
both bases. Each is an inversion since the first greedy order prefers
the X member and the second prefers the Y member. Each edge alone
witnesses connectivity in both surviving graphs.

**At least min(|X|,|Y|) − 2s pairs can be matched.** Trim both shores
to the smaller size m. In an empty rectangle of x rows and y columns,
each missing edge fails at X or at Y, so

    xy ≤ sy + sx.

Hence min(x,y) ≤ 2s and x+y ≤ m+2s. Apply Hall's theorem with 2s
dummy neighbours, taking the rectangle of any row subset and the
complement of its neighbourhood.

The hypothesis follows if all sets up to rank minus s are independent
in each local matroid. Indeed a fundamental circuit has more than
rank minus s elements. The independence condition survives deletions
and independent contractions by adjoining the contracted set.

This combines with splitting. At a dirty leaf (A ≠ B) the number
of unmatched labels is at most

    ||X| − |Y|| + 4s ≤ D(V) + 4s ≤ (1+4s) D(V).

Clean leaves use the existing exact matching argument. Thus a fixed
s costs only a constant factor in the k+2p budget, regardless of
leaf size. In particular for paving matroids (every set smaller than
rank is independent) one can use s = 1 at the root. Optimisation
itself is also easy there. Select the lightest rank minus one labels,
then take the lightest feasible extension. Rank zero is immediate.

## The example

Take integer d ≥ 64. Use the 2d labels −d,…,−1,1,…,d and the rational
columns

    v(t) = (1,t,…,t^(d−2),t^d).

Any d−1 columns are independent by the first d−1 rows. A d-set is
dependent exactly when its labels sum to zero. Indeed the monic
degree d polynomial vanishing on them has coefficient of degree d−1
equal to minus that sum. Its vanishing gives a row dependence exactly
when this coefficient is zero. Every d+1 columns span since replacing
one member of a d-set changes its sum.

Let G be the negative labels and H the positive ones. Put G first
in P and H first in Q. Both are bases, and every single cross exchange
is legal at both since d(d+1)/2 > 2d. Remove one negative label from
the graphs. At any node V the outside negatives F are contracted in
A and the outside positives J in B, with the other outside labels
deleted. Put a = d−|F|, b = d−|J|. These are the local ranks.

On any common order both greedy answers are contained in the answer
for the ordinary restriction to V, by diminishing returns. Thus their
symmetric difference is at most 2d−a−b, the number of missing labels.
At the root the rank difference already gives equality.

## No large surviving set is clean

Suppose 1 ≤ 2d−|V| ≤ d/8. Different ranks suffice unless
|F| = |J| = t, where 1 ≤ t ≤ d/16. We construct a set T of d−t
survivors with sum −sum(F). Then F ∪ T is dependent and J ∪ T is a
basis, because sum(J) > 0 > sum(F). Scanning T first witnesses a
disagreement.

* If d−t is odd reserve one survivor for T. Let e be its value, or
  zero if none was reserved. The remaining target −sum(F)−e has
  magnitude at most (t+1)d. Split it into q = t+1 integer summands
  in [−d,d] by repeatedly taking as much as possible towards zero.
* Realise each summand z by two fresh labels. There are at least
  (d−2)/2 disjoint pairs with sum z in the original set. Indeed
  [−d,d] and [z−d,z+d] share at least d+1 integers. Exclude 0, z
  and a possible fixed point z/2, then pair x with z−x. At most
  2t+1+2(q−1) = 4t+1 < (d−2)/2 labels are unavailable before any
  choice.
* The remaining number needed is even and nonnegative since
  1+2q ≤ d−t. Fill with opposite pairs. At least d−(4t+3) ≥ d/2
  such pairs are still intact, enough even for d labels.

## Following the larger child

Write l for the size of the child charged first and r for the other.
In A the first child's rank is at least min(l,a−1) and equals a if
l > a, by adjoining F. The analogous bounds hold in B. Therefore

    price ≥ min(l,r,⌊d/8⌋)

whenever at most d/8 labels are missing. Below both ranks the price
is l, above both it is r, and between them inclusive it is at least
min(a,b)−2 ≥ 7d/8−2. Either orientation works.

For p < ⌊d/8⌋ follow the larger child. Each discarded sibling has
size at most the price just paid, so at most 1+p labels are missing
throughout. This proves the claim. For any fixed size-to-disagreement
ratio, reaching only clean or sufficiently small leaves requires
linear price.

## Verification

[DenseSplit.lean](../../LinearMatroid/DenseSplit.lean) proves the cut bound
from the rank profiles, the largest-leaf bound for arbitrary such
trees, the signed sum decomposition, disjoint pair packing given
pair availability, and the empty rectangle inequality. The column
representation, counting the available pairs, completing with opposite
pairs and the matching application are written arguments.
