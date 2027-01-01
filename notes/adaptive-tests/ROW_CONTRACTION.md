# Predict a basis, then ask when the rows become spanned

[Sampling the outsiders](../sampling/PACKET_SURPLUS.md) provides an alternative when their joint error is small and many prerequisites share a few first users.

Let N be a relaxation of M of the same rank r on n labels.
Every M-independent set is N-independent. Suppose we have bought
the minimum basis Y of N, with public tie breaks. Y need not be
independent in M. We give an expected O(n) further comparison step
that constructs **a set W of actual outsiders to contract**. After
contracting W every other outsider loses. Consequently

* solve (M/W)|Y, of corank |W| if W is independent,
* contract its r−|W| winners in the original problem and solve
  the residual of rank |W|.

The first winners are genuine. W itself may contain losers. The
second solve has access to all labels except the certified winners,
including W. This is the dual form of [retention](THIN_RESTRICTION.md).

One can always use all outsiders as rows. In the block construction
below one reference basis suffices, for **arbitrary matroids**.
If h distinct labels are reported as set maxima and d = r−r_M(Y),
then we can achieve

    |W| ≤ h d.

We also get an **exact** price given the relative order of just
those h labels, and a repeated-key method to obtain the corresponding
W without sorting. The price is the worst number of winners outside
Y given these data. Both conclusions apply even for a dependent Y.

## The row condition

Write cl for closure, X = E−Y and B for the available rows. Require
for A ⊆ Y that

    cl_N(A) ⊆ cl_M(A ∪ (B ∩ cl_N(A))).                         (1)

Taking B = E is automatic. We only process b in B−Y. Put

    D_b = {y in Y : Y−y+b is a basis of N}.

Thus b belongs to cl_N(A) iff D_b ⊆ A. Each member of D_b is
cheaper than b. An empty D_b indicates a loop of N, hence of M.
Ignore those rows.

Ask for the last member t(b) of every D_b. This costs expected
O(n) comparisons by [batched set maxima](../../THEORY.md#verification-and-sampling).
For each distinct returned label t set

    C_t = {b : t(b) = t},      A_t = union of D_b for b in C_t.

Every label of A_t is at most as expensive as t, even if it has
nothing to do with a particular row b of C_t. In each C_t take
a basis W_t over A_t in M, meaning a basis of (M/A_t)|C_t.
Then C_t lies in cl_M(A_t ∪ W_t) and

    |W_t| = r_M(A_t ∪ C_t) − r_M(A_t)
          ≤ |A_t| − r_M(A_t) ≤ d.

Indeed N spans the whole group from A_t and nullity is monotone.
Use a basis W of the union of the W_t. One may further reduce the
bill by processing groups in any order and adding just enough rows
over A_t and the W already paid for.

To prove the certificate, at any actual price cut let P be its
cheap prefix and A = P ∩ Y. Then P ⊆ cl_N(A) by greedy. All rows
of B−Y in this closure have t(b) in A or are loops. Thus their
whole groups are spanned in M by A and W. By (1),

    P ⊆ cl_M(A ∪ W).                                          (2)

The same argument at the cut immediately before any outsider x
includes x on the left, since x already loses in N. This proves
the two-solve rule by diminishing returns. It also proves that
members of X−W lose in M/W on every compatible order.

**No maxima variant.** Use a group for each distinct D_b with
A equal to that set. Process in inclusion order. At a group one
may add all rows of strict predecessor groups to the conditioning
set for free, since they are already spanned by the paid rows and
A. This is the same induction for any known inclusions. With
B = E it recovers the dual [defect bill](DEFECT_ROUTES.md).
One can choose the cheapest valid certificate after the comparisons.
With maxima one may also use all rows at earlier known deadlines.

## Exact answer given the order of maxima

List the groups by increasing t. Use U_i for the union of A through
group i, V_i for the union of C through group i, V_0 empty. Put

    k = Σ_i [r_M(U_i ∪ V_i) − r_M(U_i ∪ V_{i−1})].             (3)

**Theorem.** Among all orders with proxy answer Y, the specified
maxima and their specified order, the largest number of true winners
outside Y is k. The minimum size of a single W ⊆ X certifying that
all remaining outsiders lose in M/W for every such order is also k.
In the second minimum one may restrict W to B−Y at no cost.

For each i buy a basis of C_i over U_i ∪ V_{i−1}. The purchased
rows together are independent even without the prerequisite labels.
Every earlier group is spanned from U_i and the earlier purchases
by induction. This proves (2) and the upper bound. Any universal
W costs at least the maximum number of outside winners, since
contracting W leaves at least r−|W| winners of the original scan.

For attainment, at group i present the still absent members of U_i,
with t_i last, then present C_i. Each t_i is new since all previous
requirements ended strictly earlier. Every row loses in N and all
presented Y labels win there. Finish with the rest of Y and then
all remaining outsiders. The rank gains on the row batches are
exactly (3), proving equality. We condition only on the stated record,
ignoring any extra comparisons used to obtain it.

### Computing an optimal payment without the full order

Sorting the h maxima takes O(h log(2+h)) comparisons. Alternatively
give each y in the union of the A_t the **first** t with y in A_t.
Another batched extrema call finds these labels in expected O(n)
comparisons. Give each row b its key t(b). Use all these labels in
one restriction of M on h distinct keys. Within each key put the Y
labels first, ending with t, then the rows. These tie breaks are
public. This is precisely the attaining scan through the last group.
Its winning rows are a valid minimum W.

With H = 1 + log* n, the [repeated-key algorithm](../repair/HYBRID_PASSES.md)
therefore gives an expected additional cost, including the extrema, of

    O(n + h H log₂(2H+n/h) log₂(2+n/h)).

Use zero for the second term at h = 0. In particular this is linear
for h ≤ n/(H log₂²(2H)). No sorting of the Y labels is required.

## Column blocks on an arbitrary matroid

Fix a basis B of M and partition E into groups, taking B as one
group and splitting E−B arbitrarily. For S_i the trace of S in group i
define

    r_N(S) = min over Z ⊆ B of
        |Z| + Σ_i [r_M(Z ∪ S_i) − |Z|].                       (4)

This is the row formula of [cycle packing](CYCLE_PACKING.md)
for arbitrary ranks. The score is jointly submodular in S and Z
by taking unions of the specified inputs inside each rank and
subtracting modular terms. More explicitly, the image of a meet
is contained in the meet of the images, and joins agree. Minimising
preserves submodularity. Scores are monotone in S with unit-bounded
marginals. The minimum is zero at the empty set, dominates r_M by
subadditivity after contraction, and equals r on E by taking Z = B.
Hence this is an equal-rank matroid relaxation.

If x is spanned in N by A, take a minimising Z for A+x. The score
at A is at least r_N(A) so it too is optimal, and adding x to its
own group costs zero. Thus x is spanned in M by Z and A. Every b
of Z can be added at zero cost to the score for A, so Z ⊆ cl_N(A).
This proves (1).

Only the fundamental supports of a group's labels are needed in
the row interface. Indeed coordinates outside their union add their
full rank even over the group and the retained coordinates, by
independence of B and spanning by the union. The B group itself
contributes |S_B−Z|, one binary penalty per row. Thus bounded
groups with bounded support unions give a linear-size bounded-arity
presentation and expected linear comparisons for Y by
[small tables](ROUTE_TIMES.md). Singleton groups give fundamental
matching. No representability is used.

## Why asking for maxima matters

Use binary coordinates a_i,b_i for 1 ≤ i ≤ m. Besides the coordinate
labels use columns u_i = a_i + b_i and v_i = a_i + b_i + a_{i−1},
where a_0 = 0. Give all columns priority over all coordinates,
with the two columns of pair 1 last among the columns. Use singleton
groups off B. The proxy takes all columns by matching inside each
pair. Their rank is 2m−1 since their span contains the m pair sums
and a_1 through a_{m−1}.

The [matching component formula](SLOT_PACKING.md) charges m given
just Y. Each pair has diagonal rank one. But the prerequisites of
either coordinate of pair i are exactly the columns of pairs 1
through i. To free its slot by removing one matched column we can
shift through v_j from each preceding pair's slot to the next pair,
using the free choice within a pair. A later removal cannot free
a slot since the first i pairs already fill their own rows. Thus
**every maximum is the same label**. The new certificate costs one,
which is necessary by the rank of Y. This uses no further knowledge
of the order inside Y.

## Implications and limits

After paying for Y, even the unsorted certificate gives exact expected
O(n + |W| H log₂²(2H)) further comparisons by
[single prediction repair](../repair/SAMPLE_POTENTIAL.md), since at
most |W| winners are outside Y. More importantly, on two disjoint
bases an expected |W| ≤ 0.265r at linear preparation cost would
suffice for linear optimisation on all matroids by
[joint sampling](../sampling/JOINT_TILT.md) in the dual orientation.
Indeed the dual of (M/W)|Y has rank |W| and its losers are original
dual losers. We have no such universal construction. Neither the
cost of Y nor the number of distinct maxima is bounded in general.

[Lean](../../LinearMatroid/RowContraction.lean) proves (1) from the
score hypotheses, propagation through prerequisite inclusions, the
reduction to row tests, winner lifting, the group bill and the
one-step rank accounting for a covering set. Construction of the
rank presentation, attainment and algorithmic costs are written
arguments. [Enumeration](../../scripts/check_row_contraction.py)
checks all orders in 83 small presentations including Vámos. The
5,509 distinct records attained the predicted bounds. The strict
improvements came from the explicit staircase, not the random cases.
