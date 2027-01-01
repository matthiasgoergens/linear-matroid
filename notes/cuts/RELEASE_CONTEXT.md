# One cut predicts every release

[Cut envelopes](CUT_ENVELOPE.md) make this construction simultaneous over a family of orders, with an additive charge for exceptional labels.

[Sampling whole blocks](../sampling/BLOCK_SPONSOR.md) certifies membership for
every later block release containing the sample. Fair coins leave
at most four times the mean cut cost in expected unresolved labels.

Fix the strict weight order, a reference basis B of a matroid M, and a
partition of the labels into blocks. Write X for the other labels.
Releasing S means contracting B − S and deleting X − S. Write G_M(S)
for the free greedy winners. There are |B ∩ S|. This models undoing
arbitrary earlier decisions at B. The order stays fixed throughout.

Take a fair independent coin per block, giving sides R and T. Subscripts
denote intersections. Solve just the release of B_R ∪ X_T and lift
the answer to a basis F by putting back B_T. Write

    k(R) = |F − B|,     K = E k(R).

**Theorem.** From F and the unweighted structure alone we can build
a direct sum D across the given blocks with basis B such that

    E err(D) ≤ 8K,    err(D) = max_S |G_D(S) − G_M(S)|.

The maximum is *inside* the expectation. Even someone who knows D and
the order can choose the release. Evaluating D still requires local
optimisations. The [two-cut argument](../prediction/CROSS_CONTEXT.md) gave the same
constant for one query using two auxiliary solves.

There is also a converse. Every such direct sum returns just the free
rows on every cut query, since within a block either all rows are
contracted or all outsiders deleted. Hence

    K ≤ max_R k(R) ≤ min_D err(D) ≤ E err(D) ≤ 8K.

In fact max_R k(R) ≤ 4K. Start at a maximising cut. Keep its row
blocks that agree with a fresh cut, contracting the other rows.
Every retained losing row still loses, so in expectation at least
half the old outsider count remains. Now retain just the old outsider
blocks that agree with the fresh cut. Their coins are independent
of the row coins. Each retained winning outsider still wins. Finally
expand to the fresh cut. Undoing row contractions preserves outsider
winners, and adding outsiders cannot increase the number of row winners.
This is the [two thinning argument](../sampling/SHARED_SAMPLE.md) on disjoint
families of blocks.

## Building the model

Write F = B_T ∪ C ∪ Z with C ⊆ B_R and Z ⊆ X_T. Put k = |Z| = k(R).

* For i in T contract F − Bᵢ, restrict to Bᵢ ∪ (Xᵢ − Z) and restore
  Z ∩ Xᵢ as loops. Bᵢ is a basis.
* For i in R apply that same rule in the reversed dual with reference
  X and sides swapped, then dualise the block back. The lifted answer
  needed there is exactly E − F by complementation of feasible bases.
  The dual block has basis Xᵢ, so the primal block has basis Bᵢ.
  In particular B_R − C become coloops.

For i in T let Uᵢ = X_T − (Xᵢ ∪ Z). Let zᵢ count Uᵢ winners against
Bᵢ after contracting F − Bᵢ. Define zᵢ* on R by the dual rule.
The [single-block toggle inequality](../prediction/CROSS_CONTEXT.md#move-one-block-across-the-cut)
gives E Σ_T zᵢ ≤ 2K. Its dual gives E Σ_R zᵢ* ≤ 2K since the dual
cut exchanges exactly k elements. These tests need never be run.

## A bound independent of S

Use the following observation in each projection. With basis I, test
all challengers U against I, and count z challenger winners. Contract
any subset of I, allow just some of U, and include any additional
local competitors. At most z allowed challengers win. Indeed deleting
the additional competitors and undoing the contractions preserves
each of those winners. Restoring omitted challengers can only reduce
the row count at fixed rank. Thus adding the allowed challengers to
a local pool containing the free rows costs at most z local winners.

Fix S. Write G = G_M(S), P = G_D(S). First split into just two sides.
Let H_T solve on S_T contracting B_R and B_T − S. Define H_R
symmetrically. Adding outsiders X_R ∩ S loses at most k(T) winners
of H_T by the observation in M/B_R. Undoing the contractions on
B_R ∩ S preserves surviving free winners. Thus

    |H_T − G| ≤ k(T),      |H_R − G| ≤ k.

Next let J solve on S_T contracting only C and B_T − S. It contains
H_T and has at most k additional seats by rank. For each i in T add
Uᵢ ∩ S to the local release in the projection by F − Bᵢ, ignoring
the restored loops. This loses at most zᵢ predicted winners. Every
survivor belongs to J. Indeed every earlier competitor in J was
either available there or contracted, and all contractions of J
were already imposed there. Greedy independence therefore persists.
This includes the case where some of Z are unavailable in S.

Hence |P_T − H_T| ≤ k + Σ_T zᵢ. On the dual side the corresponding
two-side and local releases give the complements of H_R and P_R
within S_R by minor duality. Their sizes agree, so the reverse
difference gives the same distance. Adding the four bounds gives

    err(D) ≤ 3k(R) + k(T) + Σ_T zᵢ + Σ_R zᵢ*.

Averaging proves the theorem.

## A matrix consequence

In basis coordinates [I | A] over any field, let μ denote minimum
completion rank specifying only entries (b,x) with x cheaper than b,
as in [the ordered matrix lemma](../layouts/ORDERED_MATRIX.md). For block
diagonal matrices D we obtain

    max_R k(R) ≤ min_D μ(A−D) ≤ 8K.

Indeed μ(A−D) bounds err([I | D]) by restricting a completion to
the free rows and columns of each query. For the upper bound let
Y = B − F. The basis property makes A[Y,Z] invertible. Set

    L = A[:,Z] A[Y,Z]⁻¹ A[Y,:].

Use zero for an empty pivot. Take D to be the diagonal blocks of
A−L. Pivoting to F gives precisely this residual on unexchanged
rows and columns by eliminating the Y coordinates. The residual
vanishes on Y and Z. In the dual the same computation uses negative
transpose, so this represents the constructed blocks on both sides.

Complete A−D separately on four rectangles. The two cross rectangles
cost k(R) and k(T) by the ordered matrix lemma. On each same-side
rectangle pay rank at most k for L. What remains on T consists of
off-block residual entries. Each block row i costs zᵢ by the same
lemma in the pivoted coordinates against Uᵢ, extending the completion
by zeros. On R use block columns and the reversed dual, costing zᵢ*.
Adding the padded completions proves the same pointwise bound as
above for μ, and hence the claimed existence bound.

## Paying for the cut

Suppose on every input we can choose B and blocks in expected O(n)
comparisons with E K ≤ κn for a fixed κ < 1/324, and solve the
resulting local problems in expected O(n) comparisons altogether
(for instance with bounded block sizes). Then exact optimisation
takes expected O(n) comparisons.

Use one [square repair level](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
for the cut with the free rows as prediction. Its expected size is
n/2 and its expected number of wrong bits is 2 E K. At rate 1/9 the
expected child volume is at most n/9 + 32 E K. Use the exact cut
answer to build D. Solve D on the full input and use that prediction
for another square at rate 2/9. At most 16 E K bits are wrong in
expectation, giving volume at most 4n/9 + 112 E K. Together this is

    (5/9 + 144κ)n < n.

Recurse with fresh plans on the children as in square repair. Define
the second square using the mathematical cut answer before executing
the dependent calls. Conditional expected volume decays geometrically,
so the tree is almost surely finite and induction gives exactness.
We still lack a universal plan construction. In particular one huge
block makes K zero while leaving the original problem as a local solve.

## Checks

[Lean](../../LinearMatroid/ReleaseContext.lean) proves the uniform challenger
and loss estimates, combination of the directional bounds and budget
arithmetic. The direct-sum construction, duality, matrix argument and
recursive algorithm above remain paper proofs.
[The checker](../../scripts/check_release_context.py) tries every cut and release on
small binary and Vámos instances and also checks the binary matrix
model against the local projections.
