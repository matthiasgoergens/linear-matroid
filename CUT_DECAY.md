# Halving the interaction between cells

Partition a matroid into cells. Only unions of cells are allowed as
cuts. Write K for the maximum of r(R)+r(T)−r(E) over complementary
sides R,T. It measures the [price of ignoring interleaving](LOCAL_CUT.md).
All choices below use ranks alone.

**Theorem.** Fix a maximum cut R,T. On the remaining cells of T let
d_T be the maximum cut value after deleting R and c_T the maximum
after contracting R. Define d_R and c_R symmetrically. Then

    max(d_R,d_T) + max(c_R,c_T) ≤ K.

Thus there is one choice of operation, deletion or contraction, that
at least halves the maximum interaction on either side we keep.
The two residual cuts need not agree. For just one side, even a
locally maximal cut of value k gives d_T + c_T ≤ k.

The factor is sharp. Take the direct sum of a rank-one triple and a
rank-two uniform triple with singleton cells. Put one label of each
triple in R. Each triple contributes one to K = 2. Deleting R leaves
one parallel pair and two coloops. Contracting R leaves two loops
and one parallel pair. Both residual maxima on T are one.

## One side, two directions

Let N be the contraction M/R and let P be the dual of the restriction
to T. For a cell A in T the condition that moving A to R cannot
increase the cut value is precisely

    r_N(A) + r_P(A) ≤ |A|,

since the two ranks are r(R ∪ A) − r(R) and
|A| − r(T) + r(T − A). Summing and using
r_N(T) + r_P(T) = |T| − k gives

    [∑ r_N(A) − r_N(T)] + [∑ r_P(A) − r_P(T)] ≤ k.

Each bracket dominates the maximum cut in that matroid by rank
subadditivity on each part. Connectivity is invariant under duality,
so the second maximum is d_T. This proves the local statement.
In fact each bracket pays for any partition into unions of cells,
even a different partition in each minor.

## Opposite sides, different directions

Split T into A,B to attain c_T and R into X,Y to attain d_R.
Diminishing returns gives

    r(X ∪ A) ≥ r(X) + r(R ∪ A) − r(R),
    r(Y ∪ B) ≥ r(Y) + r(R ∪ B) − r(R).

Add and subtract r(E). The resulting diagonal cut has value at least
d_R + c_T. This argument works for every initial split. The diagonal
cut is at most K, and reversing sides gives the other cross inequality.
Together with the two local bounds these are all four cases of the
theorem. In particular, in **any** sequence of ordered splits into
restriction first and contraction second, the sum of the maximum cut
values at the frontier never exceeds the original K.

## Reaching a direct sum in a mask layer

Suppose each label lies in j masks and cells are the signature classes.
Let s = ∑ r(Aᵢ) − j r(E). By the [cell count theorem](MASK_PRICES.md)
a maximum cut has a side of at most 12s cells. Remove such a side,
choosing deletion or contraction to minimise the remaining maximum.
Repeat until it is zero.

The budget s never increases under these minors. Deleting a noncoloop
does not lower the overall rank, and deleting a coloop lowers all j
incident mask ranks. Contracting a nonloop lowers those j ranks and
contracting a loop changes no ranks. No other rank increases.

Consequently after at most floor(log₂ K)+1 rounds for K positive we
have removed at most

    12s (floor(log₂ K)+1) cells

and the remaining minor is a direct sum over its cells. For K zero
no removal is needed. Indeed each cell has connectivity zero, so
splitting it off preserves rank additivity. Repeat on the remainder.
One can stop earlier after h rounds with at most 12sh removed cells
and residual maximum at most floor(K/2^h).

This is a mixed deletion and contraction statement. A claim that a
bounded number of cells alone must witness K in restriction is false.
For a circuit of size n with singleton masks, s = K = 1 yet every
proper restriction is free. Contracting one element leaves a smaller
circuit for n ≥ 3, whereas deleting it immediately gives a direct sum.

## What this buys for optimisation

The direction has a literal interpretation in greedy order. Move the
removed side stably to the front for contraction or to the back for
deletion. Solve it in the corresponding restriction or contraction
and continue on the retained side. Each move costs at most the current
cut value in missed winners, by counting the change on the promoted
side. Hence solving the removed groups and the final cells separately
in their induced minors misses fewer than 2K winners for K positive.
The bound follows by summing the geometric series. These are disjoint
subproblems, with each removed group solved as a whole.

For prediction alone the local cut algorithm already gives K. The
extra information here is structural. We can confine the exceptional
groups to a few cells and get an actual direct sum on the rest.
Those groups may be large, and the chosen order may disagree with the
unknown weights. A cheap way to handle those two costs in general
would be needed for an exact linear algorithm.

## Checks

[CutDecay.lean](LinearMatroid/CutDecay.lean) verifies the two rank
budgets, subadditivity on arbitrary block lists, the diagonal estimate
from diminishing returns inequalities and the common direction bound.
The minor interpretation, iteration and mask application are written
arguments. [The test](check_cut_decay.py) checks the sharp example and
all cuts on 500 binary and Vámos partitions, including local maxima.
