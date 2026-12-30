# Let the matroid nominate the rows

[Two releases per name](DOUBLE_PIVOT.md) charge only the overlap of two spanning sets and handle hidden pairs with shared errors.

[Sampling proposed winners](TARGET_SPONSOR.md) allows a sampled
label to suggest rows to release. Here there is no matching to find.
A rank cut in the **unknown winning basis** suffices, and the cut
itself need never be found either.

Minimise in strict order. Write G for the greedy basis, r for its
size and ρ for rank. Fix a reference basis B in any public order.
For S a set of sampled names, contract S and greedily complete from
B in the public order. Call the rows taken H(S). Release

    R(S) = B − H(S).

This uses no prices. Its size is ρ(S). Enlarging S can only remove
rows from H, since each row tests independence over S and the
preceding rows. Thus adding one name activates at most one new row.

## The cut

In hindsight take **any** A ⊆ S ∩ G. Let C be the other greedy
winners through the last member of A (empty for empty A). Put

    k(A) = min over U ⊆ B of
           ρ(A ∪ U) + ρ(C ∪ (B − U)) − r.

One can use all of G − A for C at the expense of a weaker bound.
Then this is the least connectivity of a cut separating A from
G − A in the restriction to the two bases, giving common labels
parallel copies for the two roles.

**Claim.** Release R(A), contracting H = H(A). At most k(A) free
winners lie outside A, for *every* public row order.

Indeed A completes H to a basis, so nothing wins after the last
target. A free winner is a global winner by diminishing returns.
Thus all the other free winners belong to C and their number is at
most ρ(C ∪ H) − |H|. Write V = B − U. Then

    ρ(C ∪ H) ≤ ρ(C ∪ V) + |H ∩ U|,
    |H ∩ U| ≤ ρ(A ∪ U) − |A|.

Add and use |H| + |A| = r. This proves the claim. In particular
R(S) retains at least |A| − k(A) sampled winners by monotonicity.

**Sharpness for the rank bound.** The maximum of ρ(C ∪ H) − |H|
over public row orders equals k(A). On B take the restrictions of
M/A and M/C, keeping contracted labels as loops. A largest common
independent set I has size

    min_U [ρ(A ∪ U) − |A| + ρ(C ∪ (B − U)) − |C|]

by the matroid intersection min-max theorem. Put I first in the row
order. Then H contains I, so ρ(C ∪ H) ≥ |C| + |I|, giving equality.
This order may depend on A. For actual losses the bound is sharp
if all C precedes A, since then all available rank of C is taken.
For interleaved orders losses can be strictly smaller.

## Comparison consequences

Use ℓ = ceil(log₂(2n)), p = K/ℓ and independent Bernoulli sampling.
As usual sort directly for bounded n with p ≥ 1.

* **One B.** Solve the release R(S) and all one-row extensions as
  in [the cash-out step](RELEASE_SCREEN.md#cashing-out). In expected
  O(n) comparisons their union certifies at least

      E max_{A ⊆ S ∩ G} (|A| − k(A)) / p

  winners in expectation. Indeed for each x the union contains x
  if it wins on R(S+x). That event ignores the coin of x. Multiplying
  by p and summing gives exactly the expected sampled score on R(S)
  for these events. This argument allows a constant fraction of losses.
* **Many B.** Given exp(O(n/ℓ)) prepared bases, the
  [menu theorem](TARGET_SPONSOR.md) certifies at least

      E max_{B, A ⊆ S ∩ G, k_B(A) ≤ Dn/ℓ} |A| / p − εn

  winners in expectation for fixed D, ε and sufficiently large
  constant K. Use R(A) as the hidden subrelease of R(S). The
  comparison cost after preparation is expected O(n). Only one
  extra row is needed in the final batch.

For example, in a binary vector space take the unit rows as B,
v their sum, and outsiders v and eᵢ+v for every i. Price v first,
then the other outsiders, then the rows. Every singleton release
reports v. For any sampled set A of winning shifted units take U
to be the corresponding units. Both sides of the cut gain at most
one dimension beyond their units, so k(A) ≤ 2. The single-reference
guarantee is at least r−1−2/p in expectation. Neither the shift nor
the correspondence is needed. The same argument allows perturbations
in a common d-dimensional space with cost 2d if the other winners
are in that space or shifted units on the complementary coordinates.

Conversely, take a uniform matroid with G disjoint from B. Regardless
of the row order, releasing R(S) and one extra row gives at most
|S|+1 distinct winners, all from the very start of G. A different
preparation is essential. On the [five-base test](../prediction/WIDE_CAP.md)
the remaining question is how to obtain a linear expected payoff
uniformly. A negative answer for these cuts alone would only limit
this method.

[Lean](../../LinearMatroid/PivotCut.lean) proves the cut inequality
for the rank available to C, expressed as a greedy count. The
min-max argument and algorithmic consequences above are on paper.
Run `python3 -B scripts/check_pivot_cut.py` for binary checks of
monotonicity, the loss bound and the maximum over completions.
