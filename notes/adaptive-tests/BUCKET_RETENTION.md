# How much of a prediction can we contract?

[Additive pool scores](../sampling/BUCKET_PATCH.md) allow arbitrary comparisons inside buckets and arbitrary auxiliary matroids.

Fix a matroid M of rank r, a partial order of known comparisons,
and a proposed set Y. Keep X = E − Y. We may name I ⊆ Y and delete
the other proposed labels. Require **every** compatible order to
take all of I on X ∪ I. The [rank reduction](THIN_RESTRICTION.md)
then contracts I and continues on X.

We can optimise this requirement without further comparisons. For
each i in I, take its strict successors Sᵢ in the comparison order.
The exact test is that i raises rank over

    (X ∪ I) − (Sᵢ ∪ {i}).

Indeed one extension puts every nonsuccessor other than i before i,
then i, then its successors. This is the hardest test by diminishing
returns. Each i can use a different extension.

Let a(Y) be the maximum feasible |I|. For the full optimum G,

    a(Y) ≤ min over compatible orders of |G ∩ Y|.

Every true winner in X still wins in the restriction, where I also
wins. The inequality can be far from equality, but it is always an
equality for ordered buckets.

## Exact answer with ordered buckets

Assume the comparison information is exactly an ordered partition
C₁,…,Cₘ. Let Pⱼ be the union of preceding buckets, and write

    rⱼ(A) = r_M(Pⱼ ∪ A) − r_M(Pⱼ)       for A ⊆ Cⱼ.

Then, simultaneously as a formula for every X,

    a(E − X) = r − Σⱼ rⱼ(X ∩ Cⱼ).

For the upper bound, put X first in each bucket. The number of true
winners in X is exactly the sum on the right. For attainment, in
each bucket extend a basis of X ∩ Cⱼ to a basis of the bucket in
this local minor. Retain the added elements as Iⱼ. They all win even
when X goes first, and in fact they are coloops on the retained part
of this bucket in the local minor. Inductively earlier retained
buckets span their entire original prefixes. Thus I = ⋃ Iⱼ works
in every order. This construction also minimises the resulting
rank on X, since every possible full winner on X must survive. It
does not assert that the resulting minor is a direct sum.

At rank fraction ρ = r/|E| the maximum possible decrease numerator
from the [density argument](THIN_RESTRICTION.md) is therefore

    max over Y of (a(Y) − ρ|Y|)
        = Σⱼ max over A ⊆ Cⱼ of (ρ|A| − rⱼ(A)).

In particular **no positive decrease is possible exactly when each
bucket minor has fraction ρ and every subset of it has rank at least
ρ times its size**. To see necessity apply the displayed condition
to whole buckets and sum their ranks. Their total is r, leaving no
room for any strictly larger fraction. Quantitative deviations in
different buckets add without cancellation.

## A separation even on parallel pairs

Take m ≥ 2 disjoint rank-one pairs {xᵢ,yᵢ}, one choice per pair.
Let Y contain the y labels. Know just yᵢ cheaper than xⱼ whenever
i ≠ j. The prediction and its complement are both bases.

At most one xᵢ can beat its own yᵢ. Two such inversions would form a
strict cycle with two known comparisons. Every single inversion is
possible by placing all other y labels first, then xᵢ, then yᵢ,
then all other x labels. Hence the guaranteed overlap is m−1.
Nevertheless **a(Y) = 0**. For any proposed nonempty I use the
inversion at a member of I. Its own competitor still defeats it
after the deletion.

Even changing the prediction cannot produce a positive decrease
numerator from these comparisons. Each retained label must have
its partner deleted, since either order inside its pair is possible.
Thus |I| ≤ |Y|/2 for every new prediction Y. The rank fraction is 1/2.

For any fixed b ≥ 2 take disjoint copies with m = b. Query the
b(b−1) off-diagonal pairs directly per copy on an input where every
y precedes every x. This realises exactly the partial order above
with O_b(n) comparisons. The guaranteed fraction correct is 1−1/b
and retention is still zero. This concerns inference from the given
order. The algorithm could simply ask the diagonal comparisons.

[Lean](../../LinearMatroid/ThinRestriction.lean) checks survival and
[these elementary identities](../../LinearMatroid/BucketRetention.lean)
check the sum of the local rank deficits and the two-inversion
obstruction. The bucket construction is a written proof.
