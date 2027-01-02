# Pairing every prediction error through a distinct local rank loss

[Grouping by the last prerequisite](ROW_CONTRACTION.md) gives a dual retention certificate. Knowing the order of the reported maxima makes the worst error and minimum universal contraction cost coincide.

[Matching sampling rates](../sampling/MATCHED_RATES.md) shows that expected
total loss at most 0.273 r on two bases would suffice for the general
linear comparison conjecture.

Suppose M is the target and N an easier matroid of the same rank r
on the same labels. Assume every independent set of M is independent
in N. Find the minimum basis Y of N with public tie breaks, and put
X = E − Y. We do **not** know the minimum basis G of M.

For each y in Y form the neighbourhood

    H(y) = {x in X : Y−y+x is a basis of N}.

Every x in H(y) is dearer than y. The following calculation uses
no further comparisons. Group predictions with equal neighbourhoods
into blocks D, writing H(D) for the common set. Order the blocks by
reverse inclusion of neighbourhoods. Thus D ≤ J means H(D) ⊇ H(J).
Compute in the **target**

    Z_D = (X − H(D)) ∪ ⋃ {J : J is not ≥ D},
    g_D = rank(Z_D ∪ D) − rank(Z_D),
    δ_D = |D| − g_D.

Give D exactly δ_D tokens.

**Routing theorem.** There is a bijection between Y − G and G − Y,
and each pair (y,x) can be assigned its own distinct token at a
block D with

    H(y) ⊇ H(D) and x ∈ H(D).

In particular a predicted winner y with no token at any D
with H(D) ⊆ H(y) is certainly correct. An outsider
belonging to no token neighbourhood certainly loses. For any set
of predictions the number of mistakes is bounded by the number
of tokens they can reach, with the analogous statement for outsiders.
The two assignments to tokens must use the **same** subset of tokens.

This extends the [slot estimate](SPLIT_ROUTES.md) to arbitrary
equal-rank relaxations and locates the errors. All calculations
after predicting Y may take exponential unweighted work. A cheap
prediction and k = Σ δ_D give exact expected

    O(n + k L (1 + log₂ L)),    L = h log₂(2h), h = 1 + log* n,

additional comparisons by [repair](../repair/SAMPLE_POTENTIAL.md)
using [the general solver](../general/FUTURE_TREES.md).
The theorem alone gives no universal bound on k.

## The two nested cuts

Call a set A of blocks an ideal if it contains the predecessors of
each member. Write Y_A for their labels. For an outsider x put
P(x) = {D : x ∈ H(D)}, itself an ideal. Define

    X_A = {x ∈ X : P(x) ⊆ A},    F_A = Y_A ∪ X_A.

The fundamental circuit in N shows that F_A is spanned by Y_A in N.
Consequently rank_M(F_A) ≤ |Y_A|. This is the only place we need
the relaxation. In fact one can start with **any** certified
neighbourhoods H(y) of dearer outsiders satisfying those rank caps.
They need not contain all dearer outsiders.

For each D choose I_D ⊆ D of size g_D independent over Z_D.
Let B ⊆ A be ideals. On the restriction to

    U = X_A ∪ Y_B ∪ ⋃ {I_D : D ∈ A − B}

every retained label in the displayed union of I_D wins. To see this,
fix y in I_D. All cheaper outsiders avoid H(D). All labels of Y_B
belong to Z_D, since B excludes D and all its successors.
Start from Z_D and add the retained sets of blocks J ≥ D in A
in topological order, predecessors first. Each gains its full size.
Indeed Z_D ⊆ Z_J, and all earlier added blocks avoid the successors
of J and J itself. Apply diminishing returns to independence over
Z_J. So the added labels are independent over Z_D. These two sets
together cover every cheaper label in U, and y is one of the
independent additions. This proves the claim. With B empty and A
full we also get the [named retention certificate](THIN_RESTRICTION.md).

Write l(B) = |Y_B − G| and w(A) = |X_A ∩ G|. All original winners
still present win on restriction. Counting disjoint winners in U
and applying the rank cap gives

    w(A) + |Y_B| − l(B) + Σ_{D ∈ A−B} g_D ≤ rank_M(F_A) ≤ |Y_A|,
    w(A) − l(B) ≤ Σ_{D ∈ A−B} δ_D.                             (1)

For incomparable ideals use B ∩ A in place of B. This only decreases
l(B) and leaves A−B unchanged. Thus (1) holds for **all** A,B.

## One flow, two layers

Make two copies of the block order, with unbounded forward arcs
in each copy. Connect the first copy of D to the second with
capacity δ_D. The source has a unit arc into the first layer for
each displaced prediction, at its own block. Each winning outsider
has a unit arc to the sink and receives unbounded arcs from the
second copies of all blocks in P(x).

In a finite cut the sink sides of the two layers are ideals B,A,
respectively. The cut pays at least

    l(B) + Σ_{D ∈ A−B} δ_D + |G − Y| − w(A).

Indeed any winning outsider with a predecessor outside A must be
on the source side. By (1) the capacity is at least |G − Y|.
Integral max flow gives all the pairs. Each path crosses layers
once and inclusion gives the stated neighbourhoods.

There is a graceful failure mode for arbitrary certified comparisons.
If e = max_A (rank_M(F_A) − |Y_A|), the same cut proof routes all
but at most e pairs. The retention and total error bound still hold
unchanged because the full ideal has rank r. The maximum is free
to compute. No independence of Y in M is required.

## Finding the useful part of a projection allocation

Partition a reference basis into row blocks R_i. Use the matroid
union N of the projections M/(B−R_i), treating contracted labels as
loops. This is a relaxation. For every S, sum the rank increments
of S over B−R_i. The sum is at least rank_M(S), by submodularity
applied to the function T ↦ rank_M(S ∪ T) on subsets of B
(the last marginal of each row block is at most its marginal in
a telescoping order). Apply the matroid union rank formula to each
independent set of M. The ranks agree since the row blocks fill
all operands. This works for abstract matroids.

Allocate the predicted Y into local bases. From a selected y draw
arcs to labels replacing it in its own operand, omitting self arcs.
If y reaches an outsider x via selected labels, then x ∈ H(y).
Also, arcs between selected labels imply neighbourhood inclusion.

To see both claims, if x cannot replace y, the union feasibility inequalities give a set S containing x
and excluding y with |S ∩ Y| = Σ_i rank_i(S). Conversely such a
tight set prevents the exchange. Each operand has as many assigned
members in S as its rank on S, so no assigned label outside S can
point inside S. This proves the first claim. Thus a path from y to z and x ∈ H(z) imply x ∈ H(y).

One may also use the strongly connected components of this smaller
allocation graph as blocks, ordered by reachability, with H(D) the
reachable outsiders. The proof above uses only that D ≤ J implies
H(D) ⊇ H(J) and that each F_A obeys its rank cap. For this version
the cap follows because every label in F_A is spanned in each
operand by its assigned labels in Y_A. For a component in just one
operand, Z_D is spanned there by the assigned basis minus D, so
g_D = |D| by lifting independence from a contraction. Only mixed
components can cost tokens. The same proof works with arbitrary
quotient operands whose ranks sum to r and dominate the target rank
in sum on every set, provided a full allocation exists.

With bounded operands of linear total incidence, or the larger
classes in [union routes](UNION_ROUTES.md), obtaining Y takes
expected linear comparisons. One can choose the allocation and
the better of the two block tests after seeing Y.

## All cycles live, yet no tokens

Take a ring of m ≥ 3 private binary row pairs a_i,b_i. Give each pair
two copies of a_i+b_i and one private copy of a_i. Add the columns
a_i+a_{i+1} and b_i+b_{i+1} around the ring, indices modulo m.
Use the identity reference rows. Price the doubled columns first,
then the private singletons, then all ring columns, then all rows.

All cycles are [live](../exchanges/LIVE_CYCLES.md). The ring through
the a rows already requires an unbounded piece for that exact
criterion. Ordinary matching takes both copies in each pair and
misses m winners. The union of pair projections takes one copy
and the singleton per pair. No selected label has support outside
its own operand, so no mixed component remains. The token count
is zero. The ring edges could instead follow any connected
bounded-degree graph. This is an order-specific example.

## Checks

[Lean](../../LinearMatroid/DefectRoutes.lean) proves the triangular
witness for restricted greedy decisions and the counting inequality
on U from such decisions. The ideal construction, network argument
and allocation application are written proofs.
[Enumeration](../../scripts/check_defect_routes.py) checks retention
and explicitly searches for simultaneous token assignments on small
binary, projected union and Vámos examples. The token count can be
strictly larger than the actual error.
