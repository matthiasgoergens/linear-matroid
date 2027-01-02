# A shared cut for two filters over any field

[Four contractions](ANCHOR_SQUARE.md) give a field-free proof of the shared cut inequality and a mixed-minor version for arbitrary matroids.

For matroids representable over any field we can obtain the
coefficient **4** of [ordered repair](ORDERED_REPAIR.md) under
the **original block condition**. There is no cheap ordered
split hypothesis. The two sample problems need not even be
minors of the input.

For a matroid M on n labels let K(b) be the minimum, over partitions
into blocks of size at most b, of the maximum connectivity

    λ(X) = r(X) + r(E−X) − r(E)

of a union of whole blocks. Put H(b) = 1 + log* b. Use binary logs.

**Theorem.** On representable matroids, exact minimum basis
optimisation takes expected O_C(n) weight comparisons on every
strict order if, for 2 ≤ b ≤ n,

    K(b) ≤ C n / [H(b) · 2^(4√log₂ H(b))].

This relaxes [√24](JUMP_REPAIR.md) to 4. It still misses the
unrestricted problem, even on binary matroids. We charge only
weight comparisons and break ties by public ID. A representation
suffices and is unnecessary in the decision-tree model. Section 5
explains the latter point.

Three ingredients make the argument work.

1. Complete the off-block entries of a matrix at rank at most 5K.
2. Use both spaces of the correction. Their combined connectivity
   on **every** union of blocks is at most that of the input.
3. Nest the partitions without losing the asymptotic bound.
   This step works for arbitrary matroids.

## 1. Completing just the off-block entries

Fix a partition of maximum cut K. Use any basis coordinates [I | A].
The rows carry the labels of the basis, the columns of A those of
the outsiders. For a union S of blocks and its complement T write
A[S,T] for the rows in S against the columns in T. Eliminating the
identity columns gives

    λ(S) = rank A[S,T] + rank A[T,S].

Choose S maximising the **first** rank h. We will construct D with
all the required off-block entries of A and rank at most 5K. Start
by keeping both cross rectangles. They cost at most K together.

To fill the S by S square write U = colspace A[S,T]. For each
block i in S project U off the rows of i, obtaining U_i. Put
l_i = h − dim U_i. The kernels are supported in disjoint blocks,
so Σ l_i ≤ h. Moving i to T gives

    rank A[S−i,T+i] ≤ h.

Thus the columns A[S−i,i] lie in U_i plus at most l_i further
directions. Lift a basis of the further directions by zero filling
on i. Lift the U_i terms through U. We have completed these columns
at total cost at most h + Σ l_i ≤ 2h in rank. Only entries within
the diagonal blocks were unspecified. Transpose and interchange S,T
to do the T by T square at the same cost. Indeed Aᵀ[T,S] also
maximises directed rank. This proves the claim including h=0.

Write A = C + D. The matrix C is block diagonal. Factor D = UV
at rank k ≤ 5K, so U has k independent columns and V has k
independent rows. Hereafter U denotes the factor matrix.

## 2. Two tasks, one proxy basis

Let L be represented by [I | C]. Solve L separately in each block,
giving its minimum basis B. The projection modulo the column space
of U makes [I | A] and [I | C] identical. Call the common quotient
Q. It has rank r(M)−k. Every winner of Q wins in M and L, since
a dependence before projection remains a dependence afterwards.
In particular restricting Q to B preserves its whole optimum.

The dual representations [−Aᵀ | I] and [−Cᵀ | I] have a common
quotient Z modulo the column space of Vᵀ. Use reversed priorities
in the dual. Its optimum lies in E−B and consists of global losers.
The two tasks for filtering are

    (Q|B)*      in reversed order,
    (Z|(E−B))*  in ordinary order.

Both have rank k. Independently sample each task at rate p, solve
the two samples recursively and apply [cheaper-span filtering](../sampling/SAMPLE_CUT.md)
to each whole task. Rejections certify winners on B and losers
on E−B. Contract the former, delete the latter and recurse on the
residual. Add the fixed winners back. No label outside the two
pools needs consideration. On m labels the expected sample size
is pm in total, and expected residual size is at most 2k/p.

## 3. Why the spaces share every block cut

Take any union X of blocks and Y its complement. Put

    u_X = rank U[rows in X,:],   v_X = rank V[:,columns in X],

and likewise for Y. In the proxy representation the B vectors
from X form a basis of the entire X coordinate space. This holds
even if B differs completely from the initial basis, since C is
block diagonal. Projection modulo U reduces the rank on this side
by exactly k−u_Y, the dimension of the kernel lying inside X.
Consequently

    λ_{Q|B}(X∩B) = u_X + u_Y − k.

The analogous dual calculation gives v_X + v_Y − k on the other
pool. Since C vanishes across this cut, the two cross rectangles
of A are products. The dimension inequality for a composition gives

    rank A[X,Y] ≥ u_X + v_Y − k,
    rank A[Y,X] ≥ u_Y + v_X − k.

For example, the first map V on Y has image dimension v_Y and
the following map U restricted to X has kernel dimension k−u_X.
Adding shows that the **two pool connectivities sum to at most
λ_M(X)**. Taking duals and restrictions to the samples preserves
this bound. The residual is a minor of M and costs at most another
λ_M(X). All statements hold pointwise after every random draw.

This calculation charges two separate low-rank corrections without
assuming they are independent. It applies only to unions of today's
blocks. A future cut must therefore respect today's partition.

## 4. Nesting unrelated partitions in arbitrary matroids

Write K(P) for the maximum cut of a partition P and P∧Q for the
partition into nonempty intersections. Then

    K(P∧Q) ≤ 4 K(P) + 2 K(Q).

Take the direct sum L of the ordered slices along P in any order.
For every subset S,

    r_L(S) ≤ r_M(S) ≤ r_L(S) + 2 K(P).

The first inequality follows by contracting full earlier blocks
instead of just their S elements. For the second, put S first
and then stably concatenate the P blocks. The [interleaving
bound](../general/PACKED_FUTURE.md#a-sharp-interleaving-bound)
limits the winners lost to 2K(P). The new number inside S is
r_L(S), since S comes first within every block. Total ranks agree.

On each slice take a local maximum over unions of the traced Q
blocks. Their sum is at most 2K(Q). Indeed for a fixed union the
charges sum to at most its original connectivity by [ordered
splitting](DIAGONAL_REPAIR.md#2-keep-the-test-cut-fixed). Average
over fair unions and use symmetric difference as in that proof.
A union of the intersection blocks makes just such a choice in
each slice. Applying the two rank bounds to both shores proves
the assertion.

In particular, given partitions P_j with K(P_j) ≤ u_j and
u_{j+1} ≤ u_j/4, replace each by the common refinement of itself
and all later partitions. Backwards induction bounds its cost by
8u_j. Its block sizes can only decrease. We need only finite
schedules. If the ratio holds only beyond a fixed index, enlarge
the constant on the finite initial segment.

## 5. The schedule and the model

Use the [ordered schedule](ORDERED_REPAIR.md#multiscale-theorem).
Explicitly put

    x_j = ceil((j+√j)²/4),   A_j = 2^x_j,    p_j = A_j/(2A_{j+1}),
    y_j = 2x_{j+1}−x_j+j+3.

Use the largest b_j ≤ n with H(b_j) ≤ max(1,A_j/(j+1)^6).
Stop at b_j=n and solve directly. As in that proof the original
hypothesis gives K(b_j) ≤ C' n 2^(−y_j) before termination.
Indeed the logarithm of the denominator is
x_j + 2j + 2√j − O(log(j+1)), while
y_j = x_j + 2j + 3√j/2 + O(1). The terminal partition has cost
zero. These upper allowances fall by at least four eventually.
Section 4 gives nested partitions with the same bounds up to a
constant. Call their maximum cuts K_j.

Use traces of the jth partition at depth j. For a fixed union of
its blocks, Section 3 applies at every earlier depth. Thus all
depth-j charges sum to at most 2^j times its root charge. Fair
averaging once bounds the sum of the local maxima by 2 · 2^j K_j.
With W_j the expected total size this gives

    W₀ = n,    W_{j+1} ≤ p_j W_j + 20 · 2^j K_j/p_j.

This is exactly the ordered recurrence with 10K_j in place of J.
Increasing B = O_C(n) so 10K_j ≤ B 2^(−y_j) gives W_j ≤ B/A_j.
The [general block solver](../general/FUTURE_TREES.md) and filters
cost O(W_j H(b_j) log₂(2H(b_j))) in expectation. The sum including
the terminal depth is O_C(n). The same reasoning allows any
nondecreasing H starting at one with bounded successive ratios and
this solver rate for representable inputs.

The comparison algorithm can use a supplied field representation.
Alternatively at each node search finite rank tables for L,Q,Z.
Check the direct sum condition, both quotient relationships in
each polarity by rank increments, rank gaps ≤5K and the combined
cut inequality for **every** proxy basis and block union. Ensure
that the sample tasks support the later stages by checking the
resulting finite recursion backwards, allowing all bases, samples
and residual minors. The field construction witnesses success
at every stage because all generated tasks remain representable.
No recognition algorithm for representability is needed. All
this structural work is free only in the comparison model.

## 6. Why the earlier ordered split criterion is insufficient

Consider the binary matrix [I | I+11ᵀ] of rank m ≥ 4, pairing
each identity column with its corresponding outsider. Every
nontrivial union of pairs has connectivity two, by the cross
rectangle formula. Thus K(b) ≤ 2 for every b ≥ 2. The dual is
isomorphic by exchanging the two members of every pair.

Any two complete pairs form a circuit. Their sum is zero and
any three are independent, using a coordinate outside their
two indices. If both slices of an R-first split have components
of size ≤ b, R can contain at most b complete-pair labels for
b ≥ 2. Otherwise the four-element circuits join them all.
The complement T has the same bound by duality. Thus at least
m−b pairs are split. Each shore has rank at least its number
of represented pairs minus one, since projecting away the
all-ones direction loses at most one dimension. Hence

    J_b ≥ q_b ≥ λ_min ≥ m−b−2,

where the minimum is over the permitted splits. At b = floor(m/2)
this precludes any uniform constant in the ordered profile as
m tends to infinity. The matrix method simply uses C=I and a
rank-one correction. This separates the default criteria, not
the comparison complexity of the examples.

## Verification and next question

[Lean](../../LinearMatroid/MatrixRepair.lean) checks transfer of
the restricted quotient answer to the original optimum, completion
rank accounting, projected connectivity and the joint bound from
the two dimension inequalities, and the refinement arithmetic.
The [volume induction](../../LinearMatroid/OrderedRepair.lean)
is reused. Matrix construction, dimension identities, nesting
argument and probability calculations are written proofs.

A [binary check](../../scripts/check_matrix_repair.py) builds the
completion and both filters on 2,000 instances, including 1,220
changed proxy bases. It verifies exact recovery and both full
tasks' combined charge on 55,480 cuts.

The nonrepresentable question is now quite specific. Can we
always find a block direct sum and two common quotients as in
Section 5, or equivalent filter tasks on its winners and losers?
The quantities to control are the ranks of the tasks and their
**joint** connectivity. Section 4 already needs no field.
