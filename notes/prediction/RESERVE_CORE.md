# Easy probes can hide an arbitrary auxiliary optimum

The [coloured union](RESERVE_SPLIT.md#an-auxiliary-optimum-in-place-of-sorting)
used to prepare a batch contains arbitrary matroid optimisation, even
when all anchors form one basis and the outsiders form another.
On the very same examples we can prepare the guaranteed half batch
with **zero weight comparisons** given the public padding order.

More precisely, an arbitrary n-element input N reduces to the coloured
problem on 2n anchors, each with two copies. Each comparison costs at
most one original comparison. After taking the public early copies
and ignoring the public late copies, the auxiliary matroid is exactly
the direct sum of two copies of N. Thus even an approximate auxiliary
answer with h membership errors predicts the original answer with
at most h errors by reading red alone, or h/2 in expectation by reading
a uniformly chosen colour. This concerns error in the auxiliary answer.
It gives no lower bound on preparing useful probes.

## The construction

Let N have ground set E, rank r and corank q. Form disjoint padding
sets and two sides as follows.

    anchors   Y = A ∪ E ∪ D      |A| = q,   |D| = r
    outsiders X = U ∪ V          |U| = 2q,  |V| = 2r

The order of A is public, followed by E in its hidden order, followed
by D in public order. Leave X arbitrary. For a subset S write p for
its number of original elements, g for their rank in N, u for its
count in A ∪ U, and v for its count in D ∪ V. Use the rank

    min(2n, p+u+v, g+v+2q).

Start with N plus u-type loops and v-type free elements, elongate by
2q and truncate to 2n. This is the [one-cap construction](../../LinearMatroid/OneCap.lean).
Substitution shows X and Y are both bases.

## Reading the answer

Take both copies of A. They fit by splitting U and V evenly between
the two colours. Now ask whether red S and blue T from E fit as well.
If red receives i members of U and blue receives 2q−i, independence
in the third rank bound requires

    q+i    + |S|−r_N(S) ≤ 2q,
    q+2q−i + |T|−r_N(T) ≤ 2q.

Adding forces both nullities to vanish. Conversely if both vanish,
use the even split. Each colour has at most 2n labels since each
core set has size at most r. This proves the direct sum assertion.
Greedy therefore accepts exactly the original minimum basis in each
colour. The resulting 2q+2r copies fill the auxiliary rank.

## Skipping the solve

Use the same even split X = J ∪ R with q members of U and r of V
on each side. Test every member of J. For each type use a single
comparison target, omitting empty types.

* Compare U against the **last A**. Before that anchor, an x in U
  is free even over J−x and all q−1 earlier anchors. Through the
  anchor it is spanned by R ∪ A since that already has 2q loop-type
  labels.
* Compare V against the **first D**. Before it, x in V is free over
  J−x together with A ∪ E. Their rank is 2n−1 and adding x reaches
  2n. Already R ∪ A ∪ E spans the whole matroid.

The [local probe test](RESERVE_SPLIT.md#local-search) gives both
individual guarantees. No choice depends on the order of E. In fact
no probe even **mentions** E. The reduction separates the information
in the auxiliary optimum from what the probes need.

## Checks

[Lean](../../LinearMatroid/ReserveCore.lean) checks both basis ranks,
the exact equivalence between feasible colour counts and independence
in both core copies, and the four boundary rank tests. The conversion
from coloured greedy to an answer and the comparison accounting above
are written proofs. [Finite checks](../../scripts/check_reserve_core.py)
enumerate every coloured pair of core subsets for 1,424 rank tables
including uniform, binary and Vámos cases, totalling 5,815,865 pairs.
