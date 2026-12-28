# Combining overlapping guesses about tight sets

**Update.** [Zeros-first refinement](ZERO_FIRST.md) proves the additive
bound and K ≤ 2s for every matroid. It orders equal-count signatures
with zeros first, reversing the previous bit convention.

**Update.** [Mask interpolation](MASK_INTERPOLATION.md) gives the additive
bound for any number of masks in fixed lexicographic priority over every
field, and a factor of two for arbitrary interleavings within a layer.

**Update.** [Random priorities](MASK_REFINE.md) improve the factor to
logarithmic in general and an orthogonal projection gives a constant
for real and complex representations. Three masks have an additive
deterministic bound. Four have one in expectation.

Let G be the true greedy minimum basis and put

    f(A) = r(A) − |G ∩ A|.

Think of A as a guess that G fills A to rank. An actual cheap prefix
works, but A need have no particular position in the weight order.
This quantity measures the rank lost by forcing A to come first.

Given k ≥ 1 arbitrary sets Aᵢ, assign each label its k membership bits.
We want to predict G using comparisons **only within identical signatures**.
There can be 2^k signatures. Write Dⱼ for the labels with at least j
ones, with D₀ = E and D_{k+1} empty. Put

    F = ∑ᵢ f(Aᵢ),      L = ∑_{j=1}^k f(Dⱼ),
    S = ∑ᵢ r(Aᵢ) − ∑_{j=1}^k r(Dⱼ) = F − L ≥ 0.

The last equality counts each winner with its multiplicity. The
saving S is available without any weight comparisons.

**Theorem.** One ordinary minor solve per nonempty signature, on
exactly its labels, produces a basis H with

    |G − H| ≤ L + (k−1)S = F + (k−2)S.

In particular **two guesses cost at most the sum of their errors**.
For fixed lexicographic priorities [four masks](FOUR_MASKS.md) have an additive bound over any field and for singleton signatures. The general case remains open here.
There are no independence, representation or optimality assumptions
on how these sets were chosen. The inequality holds pointwise.

## Algorithm

Process larger numbers of ones first. Within a layer order signatures
lexicographically using any k−1 bits, ones first. The count determines
the omitted bit. In each cell solve the restriction to that cell after
contracting all earlier cells. Take the union. Equivalently run greedy
in this artificial order, retaining actual weight order within a cell.

The choice of omitted bit can improve the bound. In layer j set
T = D_{j+1}, D = Dⱼ. The layer matroid is the restriction to D−T
after contracting T. Define

    cⱼ(A) = r(T ∪ (D ∩ A)) + r(T ∪ (D − A)) − r(T) − r(D),
    c(A) = ∑_{j=0}^k cⱼ(A).

This is the sum of the connectivities of the A-cut in the layer
matroids. Omit a bit maximising c(Aᵢ). The sharper bound is

    |G − H| ≤ L + ∑_{retained i} c(Aᵢ).

## Why the saving pays for refinement

First consider just moving a set A to the front of an order, stably.
Old winners in A remain, since they see fewer predecessors. Outside
A no new winner appears. The distance moved is therefore the slack
of A in the old basis. It is at most r(A)+r(E−A)−r(E), since the
old basis uses at most r(E−A) labels in the complement.

Moving D₁, then D₂, through Dₖ to the front stably costs at most L
in total distance. Each earlier move can only preserve or add winners
in a later nested set. This yields the layers in the right order.
Now perform stable binary sorts within each layer, least significant
retained bit first. The layer minors are unchanged throughout. Each
bit costs at most c(Aᵢ) by the same argument in those minors.
These sorts describe the proof. The algorithm only solves the final
cell minors. In particular it never has to learn a cross-cell order.

**Key inequality.** For every input bit A,

    c(A) ≤ S.

Remove A and let Rⱼ denote the levels of the remaining k−1 bits.
Then Dⱼ = Rⱼ ∪ (A ∩ R_{j−1}) for 1 ≤ j ≤ k. Put B = A ∩ R_{j−1}.
The two sets in the positive rank terms of cⱼ(A) are T ∪ B and Rⱼ.
Also T ∩ B = A ∩ Rⱼ. Submodularity gives

    cⱼ(A) + r(Dⱼ) + r(A ∩ Rⱼ) ≤ r(Rⱼ) + r(A ∩ R_{j−1}).

Sum over j = 1,…,k. Layer zero contributes no connectivity, R₀ is
the whole ground and Rₖ is empty. Thus

    c(A) + ∑ r(Dⱼ) ≤ r(A) + ∑ r(Rⱼ),

where level sums start at 1. Dropping the nonnegative c term gives
the ordinary level-set inequality by induction from the empty family.
Applying that inequality to the remaining bits proves the key bound.
For two bits, c₁(A) is exactly S. This is why even crossing guesses
can be combined at additive cost.

## Use in the general problem

On every matroid of rank at most n/2 it would suffice to prepare masks
in expected linear comparisons with expected L plus retained cut costs
at most n/96 and expected linear total comparison cost for the cell
solves. Then use [prediction repair](../repair/PREDICT.md). Bounded cell size
is enough for the second requirement. For a single preparation, use
[one-off repair](../repair/REPAIR.md) at its smaller error scale instead.

For example, suppose k bits encode disjoint pairs by different binary
strings, giving both members of each pair the same string. In a direct
sum of parallel pairs every bit has zero slack in every order. The
cell algorithm is exact even with arbitrary interleaving. More
generally, for any matroid with these signatures, if each bit misses
at most b ranks on the input, the same procedure misses at most
k²b winners. No condition is imposed on the reverse cut. A set
containing a basis can be tight and have large connectivity when
its complement also spans.

**Necessary condition on hard priors.** For a distribution on orders
write p for the membership marginals and V = ∑ pₓ(1−pₓ). Replace f
by r−p in the formula for L. All the other terms in the sharp bound
are unweighted. Let a be the best expected squared movement of the
marginals per comparison as in [posterior learning](../prediction/POSTERIOR.md).
For any fixed masks, let C be the cost of sorting within their cells
using mergesort, bounded by ∑ |cell| ceil(log₂ |cell|). Then

    L + ∑_{retained i} c(Aᵢ) ≥ (V − a C)/2.

Given the transcript let q be the posterior marginals. Its total
variance is at most twice the conditional expected number of
misses of H, since qₓ(1−qₓ) is bounded by the conditional probability
of a wrong membership bit. The expected variance drop is at most a C. Rearranging gives the claim.

In particular when the signature cells are bounded and a tends to
zero, any hard prior with linear V must pay linear slack or linear
refinement costs. The masks can be chosen by free search over the
prior. Finding suitable masks or a complementary algorithm when
these costs are large remains open.

## Checks

[MaskLayers.lean](../../LinearMatroid/MaskLayers.lean) proves the slice
inequality, telescoping, level-set inequality and per-bit saving
for arbitrary nonnegative submodular functions vanishing on the
empty set. The greedy application and posterior argument are
written proofs. [The Python check](../../scripts/check_mask_layers.py) tests the
stable moves, the final minors and both bounds on small binary
matroids and Vámos. It also records the outcome of testing the
stronger additive conjecture, which is separate from the theorem.
