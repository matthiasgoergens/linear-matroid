# Two easy support passes can leave any matroid

[Cheapest claimants](SLOT_PRICES.md) give a certified fraction of
the rank when the positive greedy increments of a bounded integer
submodular presentation are easy to find. Even if that support is
trivial to compute in **both** polarities, the residual problem can
be arbitrary. This concerns the general submodular version. Sparse
ordinary transversal matroids already have a [linear comparison
algorithm](../adaptive-tests/ADAPTIVE_BALLS.md), including minors
charged at original size.

## What can be hidden in a second unit?

Let F be normalised, increasing, integer submodular with singleton
values at most two. Its physical matroid uses the inequalities
|I ∩ S| ≤ F(S). Suppose the positions of positive increments of F
in every order coincide with the greedy basis of a fixed matroid B.

**Characterisation.** Precisely these functions are

    F = rank_B + rank_Q

for a quotient Q of B on the same labels. Here quotient means that
anything spanned in B is spanned in Q. The physical matroid is the
matroid union of B and Q by the union rank formula.

Indeed put any set first and a specified new label next. Its marginal
in F is zero precisely when its marginal in B is zero. Subtract B's
rank. The new marginal is zero there, and otherwise zero or one.
For nested sets, if B's marginal stays one, diminishing returns
survives subtracting one. If it drops to zero the residual marginal
also drops to zero or stays zero. These are the matroid rank axioms
and the quotient condition. The converse follows by adding ranks.

## The three-copy construction

For **any** matroid N on m names, introduce three physical labels per
name. For a set S write U for the names it touches and use

    F(S) = |U| + rank_N(U).

Here B allows one per triple and Q is the parallel expansion of N.
The physical independent sets are exactly those taking at most two
per triple with the doubled names independent in N. One copy per
occupied name goes to B and the extras to Q. Equivalently, test F
on individual triples and then on the union of the doubled triples.

A basis takes one from every triple and a second from the names in
a basis of N. Complementing shows that the dual is the **same**
construction on N*. In either direction the support is just the
first label in each triple, on every restriction and for every order.
Only singleton values one and two are needed for nonempty singletons.

Thus the two passes certify the cheapest copy as a winner and the
dearest as a loser. Contract the former and delete the latter.
The middle copies carry exactly N. To embed any input order put
one public copy of each name first, the original labels in the
middle, and one public copy each last. No comparisons of the original
labels are needed for this embedding. Conversely find the three
roles within each triple and solve N on the middle prices.

Even when N is balanced the construction is balanced, with rank
3m/2. For loopless and coloopless N every singleton value in both
presentations is two. The example shows why a reduction needs
control of later minors. It gives no superlinear lower bound.

[Lean](../../LinearMatroid/HiddenSlots.lean) proves the decomposition
from the marginal conditions and pointwise domination (obtained by
summing the marginal inequalities from empty on finite sets), plus
the triple arithmetic. The union application and dual identification
are written arguments. A [check](../../scripts/check_hidden_slots.py)
compares direct inequality tests to middle-copy optimisation on
1,000 random binary examples including loops.
