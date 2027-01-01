# Refine two rounded ranks together

[A lattice version](FLAT_SCALE.md) allows arbitrary prices on cyclic flats and charges height and the number of split groups.

A coarse count need not predict each key to the same precision.
Instead compute two count vectors that bracket the truth. Spend
the next solve only on the difference. For the presentations below
we can do this deterministically, with **zero comparisons outside
ordinary basis calls**. Neither the presentation nor the calls
need respect the original matroid's minor class.

Take v labels sharing m keys with public ties. Write aᵢ for the
multiplicity of key i. Let F(X) be the rank of all labels with keys
in X. We use the [whole first answer](GRID_RANK.md#decode-with-the-entire-answer)
to choose the next matroid.

## Presentation and bound

Allow hidden bits and any family of feasible joint sets closed
under union and intersection, projecting onto every visible subset.
In particular any number of fixed implications are free. Suppose,
up to an additive constant,

    F(X) = min over feasible (X,Z) of
           [ b(X,Z) + Σᵢ cᵢ fᵢ(X,Z) ].

Here b is integer modular, the cᵢ are nonnegative integers, and
the fᵢ are monotone integer submodular on the joint domain.
Write osc for maximum minus minimum. Define

    L = 3m + |support of b| + Σᵢ osc(fᵢ).

All computation on this description is free. A matroid rank term
costs at most its rank, once, however large its multiplier. The
formula also works if an fᵢ is nonincreasing instead, rounding its
coefficient in the opposite direction.

**Theorem.** For every integer k ≥ 1 and L ≤ v, k sequential
ordinary calls of total volume at most

    4 k L ⌈(v/L)^(1/k)⌉

suffice. Use a direct solve whenever cheaper. In particular L = O(m)
gives O(√(mv)) volume with two calls, or O(m log₂(2+v/m)) with
logarithmically many calls. These are input sizes, not running times.
Using the [general solver](../general/FUTURE_TREES.md) multiplies
the latter bill by O(H log₂(2H)), H = 1+log* v, in expected
comparisons. The reduction uses no randomness of its own.

This complements [sampling terms](WEIGHTED_BRACKETS.md). Here the
rank of an atom is paid even at a tiny coefficient, but there is
no squared increment charge and no need to pay for all hidden bits.

## Why the rounded gradients are ordered

Say G precedes J if J−G is nondecreasing under inclusion. Equivalently
every one-step marginal of G is at most its counterpart in J on a
Boolean domain. This is the [quotient order](../structure/QUOTIENTS.md)
for matroid ranks.

Minimising out hidden bits preserves this order. Write G,H for the
joint objectives and G',H' for the minima. For A ⊆ B use minimisers
x of H at B and y of G at A. Try their meet u for H at A and their
join w for G at B. Then

    H'(A) + G'(B) ≤ H(u) + G(w)
                   ≤ G(x) + G(y) + (H−G)(x)
                   = H'(B) + G'(A).

The second step uses submodularity of G and u ⊆ x. Each projected
objective is submodular by the same meet and join argument. Also
H'−G' stays between the minimum and maximum of H−G by testing
each minimiser in the other objective.

First move all old visible bits to hidden bits Y. On new visible X
add the cost

    Σᵢ aᵢ [i in X but not in Y].

The minimum remains F(X), since F(X) ≤ F(X∪Y) ≤ F(Y)+a(X−Y)
and Y=X works. Each penalty is a rank-one OR on the two bits
minus the indicator of the hidden bit, times aᵢ. This adds at most
2m to the presentation charge, already allowed in L. Keep the
new modular terms separate if necessary. No old constraints touch
the new visible bits.

At integer scale q round each coefficient down and up to multiples
of q, including signed modular coefficients. Reverse the choices
on nonincreasing terms. Let G_q and H_q be the resulting projected
functions in original units. The joint difference of upper and
lower is nondecreasing and has oscillation at most qL. At divisible
scales q = t p we have, in the preceding order,

    G_q ≼ G_p ≼ F ≼ H_p ≼ H_q.

Indeed this holds termwise before projection. The visible OR terms
give nonnegative projected increments at most q⌈aᵢ/q⌉, since the
same hidden choices are feasible at both endpoints of a visible
step. All increments are multiples of q. Along **every** key order
the upper minus lower increments are nonnegative and sum to at most
qL by telescoping. No coordinatewise allocation of that gap is needed.

## Pay only for the remaining intervals

At each scale solve for both vectors of increments divided by q.
Subtract empty values and use [symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies).
Both problems fit a single ordinary call by direct sum, with ties
refining the key order. At scale one the two vectors coincide and
[decode the original basis](COUNT_REPAIR.md#from-counts-to-answers).

At the first scale q this costs at most 2(v/q + m). If the answers
in scale-q units are l,u, each answer at scale p=q/t in its own
units lies between t l and t u coordinatewise. Contract that lower
prefix and delete beyond that upper prefix in each new symmetric
matroid, clipping to available copy counts. The true greedy basis
takes exactly a prefix at each key. Thus all these choices are
correct. Only

    2t Σᵢ (uᵢ−lᵢ) ≤ 2tL

copies remain. Include contracted copies on return. Set
t = ⌈(v/L)^(1/k)⌉ and use t^(k−1), …, t, 1. The first call
costs at most 2(tL+m), proving the bound. For logarithmic depth
use powers of two starting at the first power at least v/L.

## Examples and limits

* In [weighted selection](../batches/SLOPE_GAP.md) a single helper
  with fixed per-key error allowances can cost nearly v. Use one
  bit per key for the selected inputs and a common bit for the
  quota. Pay aᵢ when input i is present but the quota bit is off,
  and pay the quota when it is on. Minimisation takes exactly the
  smaller of capacity and total present mass. L = O(m) independently
  of the sizes of the integer masses.
* A directed cut network with s finite arcs has L = O(m+s).
  Each arc costs its capacity times OR minus the head indicator.
  Infinite arcs are implications. Source and sink pins are allowed.
  This includes arbitrary branching quota trees with weighted leaf
  groups. Connect each visible key to its leaf by an arc of its
  multiplicity, and direct each node to its parent (root to sink)
  with capacity its quota. A node on the source side pays its quota
  when the parent is off and permits its entire subtree to be on.
  A node off pays the sum of its child optima. Thus the cut exactly
  implements recursive truncation. Multiple groups may share a key.
* The same calculation allows a joint matroid rank on any collection
  of hidden nodes, charged once by rank even if multiplied by a huge
  integer. One can combine such terms and arcs with overlapping supports.
  For example the [capacitated union formula](PRICE_BRACKETS.md)
  with repeated identical teams pays once per distinct team rank.
* A [bipartite obstruction](../lower-bounds/AGGREGATE_GRID.md)
  forces L = Ω(m^(3/2)) on some ranks even with arbitrary hidden bits.
  It also obstructs an unrestricted attempt to round in the quotient
  order at scale two. This leaves other whole-answer methods open.

[Lean](../../LinearMatroid/RankLadder.lean) proves preservation of
the order and oscillation under projection given the stated joint
inequalities and witnesses, and the interval rescaling step. The
presentation, matroid and complexity arguments are written proofs.
