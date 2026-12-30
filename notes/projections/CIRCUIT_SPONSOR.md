# A prescribed extension per target is enough

[Hidden changes of rank](LEAF_PROXY.md) allow different exceptions per price interval and charge a shared matrix error once per leaf.

The [two-row rule](DOUBLE_PIVOT.md) generalises to every fixed k.
There are two ingredients. We can afford k additional rows when
we know **which** rows to try for each target. And we can find the
right rows even when the only clues are small circuits after a
hidden contraction. All bounds concern weight comparisons.

## Running n searches together

Let B be a reference basis, F(U) the free greedy answer after
contracting B − U in the optimisation matroid. Use strict cheap-first
order. Sample all names independently at rate p. Consider a rule
R(S) ⊆ B with R(∅) empty, monotone, adding at most k rows per new
name. It must be computable without further prices, including on
S+x for every x. In particular knowing just the order of S does
not give the insertion position of x.

Solve F(R(S)) once. Now for each x separately start with basis

    (B − R(S)) ∪ F(R(S)).

Release the extra rows of R(S+x) in public order. To release i
remove it from the current basis and insert the cheapest label
restoring full rank. This label is the new free winner by the
[one-row identity](RELEASE_OVERLAP.md#the-algorithm). Each search
has its own basis. Each round asks at most n set minima on the
same n prices, so [batched extrema](../../THEORY.md#verification-and-sampling)
cost expected O(n) comparisons conditional on the earlier rounds.
Use fresh randomness. Thus in expected O(kn) additional comparisons
we obtain the union W of all these answers, all certified winners.
We do not compute the union over all k-subsets of rows.

For each x the event that x wins on R(S+x) ignores the x coin.
Hence

    p E|W| ≥ E |S ∩ F(R(S))|.                                  (1)

For p = K/ceil(log₂(2n)) the initial solve costs expected O(n) by
[adaptive set minima](../certificates/RANK_PILOT.md#a-useful-adaptive-primitive)
since its rank is at most k|S|. Sort directly at bounded sizes.
The [menu screening proof](TARGET_SPONSOR.md) also goes through
for these rules. Replace the size bound on R by k|S| and the score
difference by k+1, and use the prescribed searches on the fresh
sample. Screening still requires small **unsampled** loss.

## Finding rows behind an unknown contraction

Prepare any auxiliary matroid with B independent, a label for each
name and optionally extra labels. Rows and names can be separate
parallel copies. Use ρ for auxiliary rank. As in the two-row proof,
take a greedy basis R(S) in fixed order for the rank

    N_S(Y) = |Y| + ρ(S ∪ (B − Y)) − ρ(S ∪ B),
    q_S(X) = min_{Y ⊆ X} [k N_S(Y) + |X − Y|].

Here N is the dual row rank after contracting S. The same uncrossing
argument for the capacity k N proves monotonicity, empty start and
growth at most k. This calculation uses no optimisation prices.

**Circuit guarantee.** In hindsight contract any further auxiliary
set Z of rank b over S. Let U be the union of **all** row circuits
of size at most k after contracting S ∪ Z, including loops. Then

    |U − R(S)| ≤ kb.                                            (2)

To see this first use L = S ∪ Z. For every Y ⊆ B we have

    k N_L(Y − U) + |Y ∩ U| ≤ k N_L(Y).

Indeed while Y meets U choose a short circuit C through a point of
intersection and remove C from Y. In the contracted primal, adding
C to B − Y raises rank by at most |C ∩ Y|−1, since any one new
member is spanned by the others together with the old rows. Hence
N_L drops by at least one while at most k rows disappear. Repeat.
This proof permits arbitrary overlap.

Now N_S ≤ N_L ≤ N_S + b pointwise. Take Y minimising q_S(B) and
try Y − U for q_S(B − U). The preceding display gives

    |U − R(S)| ≤ |U| + q_S(B − U) − q_S(B) ≤ kb.

The first inequality uses independence outside U. Neither Z nor the
circuits are inputs. This also handles arbitrary vector errors in
one b-dimensional space by adjoining generators as Z.

## A sufficient condition on arbitrary matroids

For a hidden set X of desired winners give each x a set D_x of rows.
Allow shared auxiliary labels Z of rank b and shared extra rows J
of size t. Require for each x in X

* Every row of D_x belongs to a row circuit of size at most k in
  the auxiliary contraction by Z and the name x.
* x wins in F(D_x ∪ J).

For example a vector name can be a combination of up to k rows
with nonzero coefficients modulo the error space. Each such row
is spanned by the others after contracting the name and Z, giving
the first condition even if the rows become dependent. The second
condition is a separate requirement about the actual price order.

For A = S ∩ X put D = union of D_x for x in A. Each covered row
remains covered after contracting all sampled names by persistence
of span. Thus |D − R(S)| ≤ kb. By monotonicity A wins on D ∪ J.
Going from there to its intersection with R(S) loses at most kb+t
winners, since each removed row costs one. Equation (1) gives

    E|W| ≥ |X| − (kb+t)/p.                                     (3)

This also works with an expected bound on collective misses
|A − F(D)| in place of t. A hidden choice of X in (3) is fixed
before the sample. The cost in (2) is paid once across all targets.

**Recursive version.** Suppose on every two-base instance of size
2q we can prepare B and the auxiliary structure in expected O(q)
comparisons, with fixed k, E|X| ≥ δq and E(kb+t) = o(q) uniformly
over inputs. Then all matroids admit expected linear optimisation.
No advice identifying X, J, Z or the D_x is required.

Choose a sufficiently small **constant** p with
4kp(1+ceil(log₂(1/p))) ≤ δ/4. At large sizes (3) gives expected
progress at least δq/2. Pay for the first solve by the
[nested half samples](SHORT_RELEASE.md#paying-the-full-bill) with
l = ceil(log₂(1/p)) levels. The bottom restriction has expected
size at most 2pq. At each return the exact recursive solve after
filtering has expected size at most twice the expected projected
rank, hence at most 4kpq. Total expected recursive volume is at
most δq/4. The local work is expected O(q) comparisons. As in the
[two-base reduction](PARTIAL_STEP.md), repeat on the residual
problem, charging expected recursive sizes to at most half the
expected number of decisions. Sort at bounded sizes. Summing first
within a pass and then across recursion depths gives a geometric
bound. This uses a uniform preparation hypothesis on all instances,
which remains open.

## Why the extra rows matter

Take a direct sum of rank-k uniform blocks of size 2k. In each
block take the k dearer labels as rows, all other names cheaper.
Use the same matroid for the auxiliary structure with parallel
name copies. The last cheap name x needs all k rows released.
Contracting x makes the entire row block a circuit of size k.
Thus even from a sample missing that block the prescribed extension
reports x. With only two extra rows and k > 2 this is impossible
from the empty block. This separates the reports for this reference,
not the difficulty of uniform optimisation.

[Lean](../../LinearMatroid/CircuitSponsor.lean) checks the general
growth budget, circuit peeling given the local capacity drop, and
the perturbed rank inequality. The matroid interpretation and
comparison algorithm above are written proofs. Run
`python3 -B scripts/check_circuit_sponsor.py` for three-row jumps,
hidden contractions, sequential replacements and the sampling identity.
