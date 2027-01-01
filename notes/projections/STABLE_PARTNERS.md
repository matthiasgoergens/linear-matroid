# A random cut learns partners for every interleaving

Fix two disjoint bases B (old) and C (incoming) of size q ≥ 1
forming the whole ground set. Fix **only the order on B**.
For S ⊆ C let W(S) be the cheapest old basis after contracting
C − S. Thus |W(S)| = |S| and W is monotone by greedy persistence.
Take S by independent fair coins and put

    K = E |W(S) ∩ W(C − S)|.

A pairing is a bijection σ from C to B. On any interleaving, allowing
any order on C, pick the cheaper endpoint of every pair. The result
need not be independent. Write err(σ) for the maximum number of
missed optimum members over all such orders, breaking ties publicly.

**Theorem.** On every matroid,

    K/2 ≤ min_σ err(σ) ≤ 54 K.

Using only comparisons on B we can learn a pairing τ with
**E err(τ) ≤ 66 K**. The maximum comes inside the expectation.
Even an adversary who sees the learnt pairs can choose the rest
of the order. For J = 1 + log* q, L = ⌈J log₂(2J)⌉ and
P = ⌈L(1+log₂ L)⌉, learning and then finding the exact optimum
on any one interleaving costs expected

    O(q + P K)

comparisons. K is never supplied. Structural work can be exponential.
At K = 0 this recovers the perfect pairing phenomenon of
[matched cuts](MATCHED_CUT.md) for the fixed old order.

For the lower bound put C − S first, then B, then S. The true old
answer is W(S), the predicted one σ(S). In this order the incoming
prediction is exact. Repeat with the complementary cut. Every
duplicate is a mistake on at least one side, proving the bound.

## 1. Why there is a stable partner

Write d_c(S) for the unique member of W(S+c) − W(S−c).
Put a_bc = Pr[d_c(S)=b]. Each column sums to one. We prove

    Σ_bc a_bc (1−a_bc) ≤ 3K.                                  (1)

Here is a short cube calculation. Use signs +1 for membership,
−1 otherwise. Expand each output bit f_b of W in products of
the input signs. These products are an orthonormal basis by
independence. The total squared coefficient mass over all outputs
is q. Its even-degree part is 2K. Indeed complementing all inputs
negates exactly the odd terms, and the expected sum of products
of corresponding outputs at complementary inputs is 4K−q.

The half difference of f_b with bit c forced on and off is the
indicator of d_c=b by monotonicity. Its mean a_bc is the singleton
coefficient. Its mean square, also a_bc, sums the squared coefficients
containing c, by orthogonality after removing c. Summing these mean
squares gives total degree-weighted mass q. If the degree-one mass
is A, the odd terms alone cost at least A+3(q−2K−A). Thus
q−A ≤ 3K, which is (1).

All entries above 1/2 form a partial matching. For a row, condition
on all but two inputs. A monotone Boolean function of two bits has
sum of influences at most one (constant, projection, AND or OR).
Average to rule out two large entries. Columns already sum to one.
Complete arbitrarily to σ. Every unselected entry is at most half,
so

    D = Σ_c Pr[d_c ≠ σ(c)] ≤ 2 Σ_bc a_bc (1−a_bc) ≤ 6K.

This matching is for analysis. Finding its probabilities by sorting
would be too expensive.

## 2. Four masks turn average agreement into uniform agreement

In each pair, when the derivative matches, the output bit copies
the input bit. Otherwise the output bit is constant on that edge
and disagrees at exactly one endpoint. Thus

    E |W(S) △ σ(S)| = D/2,    E |W(S) − σ(S)| = D/4.

For **every** fixed T ⊆ C we claim

    |σ(T) − W(T)| ≤ D.                                        (2)

Let R be the members of T whose partners are missing in W(T).
Then W(R) avoids σ(R). Take a fair S and flip all its coins outside
R, obtaining S'. Every member of W(S ∩ R) belongs to both W(S)
and W(S') by monotonicity. Its partner is outside R, hence absent
from exactly one of S and S'. Therefore

    |S ∩ R| ≤ |W(S) − σ(S)| + |W(S') − σ(S')|.

Repeat on the complementary mask to cover all R. Each of the
four masks is uniform. Taking expectations proves (2). This step
uses only nesting and size preservation, and works for any fixed
pairing with its own D.

## 3. From extreme orders to arbitrary prices

Fix an arbitrary full order. Let G be its optimum and T = C − G
the losing incoming labels. Then W(T) = G ∩ B. Indeed contract
all incoming winners and delete all incoming losers.

As more coordinates other than c are released, the price of d_c
can only **increase**. Through an old prefix I the indicator that
d_c has arrived is

    |W(S+c) ∩ I| − |W(S−c) ∩ I|
      = 1 − [r(I ∪ F ∪ {c}) − r(I ∪ F)],    F = C − (S+c).

Shrinking F increases the bracket by diminishing returns.
Also c wins iff it is cheaper than d_c(T). Freeze the other
incoming labels to their actual decisions. With c forced we take
W(T−c), with it deleted W(T+c). The two completions differ by
just c and d_c(T).

Suppose c wins but is dearer than σ(c). On **every** edge in
direction c of the cube containing T as fixed ones, the derivative
is dearer than c and cannot be σ(c). Draw a uniform superset of T.
Each such wrong c contributes 1/2 expected bit disagreement between
W and σ on this cube. By (2) their symmetric difference never
exceeds 2D. Hence there are at most 4D such c.

If c loses but is cheaper than σ(c), use a uniform subset of T.
Now the derivative is always cheaper than c. This costs at most
another 4D. Taking the actual incoming decisions and assigning the
old slots to σ(T) misses at most D by (2). Changing to the cheaper
endpoint rule therefore misses at most 9D, simultaneously for all
interleavings.

## 4. Learn a pairing without knowing any incoming price

Compute W(S) and W(C − S) together for one fair cut. The
[count correction](../batches/COUNT_CAPS.md) construction here
has only two symmetric copies per old key. One copy of each key
is a feasible basis by the [assignment lemma](PREFIX_BLOCKS.md).
It misses exactly the observed overlap k. Apply
[mask repair](../repair/SAMPLE_POTENTIAL.md) with the
[general solver](../general/FUTURE_TREES.md) on these 2q copies
for expected O(q+Pk) comparisons conditional on the cut. Decode
both lists by the count argument.

For every c outside S obtain d_c(S) by taking the cheapest old
replacement of c at the basis (C − S) ∪ W(S). Releasing c
preserves W(S), so this is exactly the new element. For c inside
S use the complementary sample the same way. One shared minima
batch suffices. Each nomination has the desired marginal law since
the remaining bits are fair conditional on c's side.

Choose a bijection τ agreeing with as many nominations as possible.
Its expected number of differences from σ is at most 2D by the
triangle inequality. Changing a pair at one incoming coordinate
changes the selected label there at most once. Thus E err(τ)
is at most 11D. Compare the pairs and repair once more on the
original matroid. The mask has symmetric difference at most twice
the miss count, giving the advertised bill.

The hypothesis concerns just the old order. A balanced uniform
matroid has K of order q, despite easy ordinary selection. [Maximal overlap](MAX_OVERLAP.md)
can still encode an arbitrary instance. [Cutoff windows](CUT_WINDOW.md)
use the actual interleaving to isolate a smaller problem.

## Checks

[Lean](../../LinearMatroid/StablePartners.lean) checks the four-mask
inequality for arbitrary monotone size-preserving maps, the constant
edge count and spectral arithmetic. The Fourier identities, matroid
reduction and algorithmic cost are written proofs.
[The checker](../../scripts/stable_partners.py) tests every ordered
binary basis in coordinate ranks one through four, using a longest
path over prefix states to maximise misses over all interleavings.
