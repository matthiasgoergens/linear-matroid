# Low rank and nearly maximal cut connectivity are equivalent for comparisons

Let λ(X) = r(X) + r(E−X) − r(E), and let m be the smaller side size.
Always λ ≤ m. Consider finding a minimum basis, breaking ties by label,
with only weight comparisons charged.

**Two reductions.** The parameter d can vary with n.

* On 2n labels of rank n, even just λ ≥ n−d on every equal split
  suffices to reduce optimisation to linear comparisons and two problems
  on n labels of rank at most d.
* Every problem on n > 0 labels of rank d ≤ n/2 embeds in a self-dual
  matroid of rank 2n−d on 4n−2d labels with two supplied disjoint bases.
  Every cut satisfies both

      λ ≥ m−d,             n λ ≥ (n−d)m.

  In fact λ = m for m ≤ n−d. Each comparison costs at most one original
  comparison and the answer reads out directly.

Thus for an **absolute** loss budget d the reverse reduction preserves
the rank budget exactly, up to a constant change of input size. For a
**relative** loss budget ρ ≤ 1/2 use d = ⌊ρn⌋ in the first direction
and any d ≤ ρn in the second. These are pointwise simulations, including
for randomised algorithms on worst-case orders. Allow the stated size
changes when comparing size-dependent promises.

In particular even λ ≥ m/2 everywhere, self-duality and a supplied
partition into two bases together suffice as a target for the general
linear-comparison problem. Dualise and reverse prices first if the
original rank exceeds half. The construction need not preserve binary
representability. It gives no superlinear lower bound.

## From cuts to rank

Select the cheapest n labels S by linear-time selection. The cut
guarantee gives

    (n−r(S)) + (n−r(E−S)) ≤ d.

Greedy finishes S before touching its complement. The omissions in S
are a minimum basis of the dual of the restriction to S with reversed
prices. The selections outside S are a minimum basis after contracting
S. Both ranks are n−r(S) ≤ d. The second problem depends only on S,
so the calls can proceed independently. This also explains why the
cheapest half alone can be off by 2d membership bits.

## From rank to cuts

Write ▷ for the [free product](SHARED_PADDING.md#the-construction).
Appending a factor B to A gives rank
min(r_A(X)+|Y|, r(A)+r_B(Y)) on slices X,Y. Duality reverses the
factors and dualises each. In factor order greedy solves each factor
separately, since all preceding factors have attained full rank.

Given M, put k = n−d and build

    free(k) ▷ (M* ▷ M) ▷ loops(k).

Use exactly this cheap-to-expensive order, reversing prices inside M*
and using the original order inside M. Both middle factors reveal the
answer, one complemented. Across factors the answer to any comparison
is known. Reversing and dualising gives an isomorphic matroid.

The middle product has rank n. Its rank a on any s labels satisfies

    a ≥ min(s,n) − d.

Indeed on x labels of the dual and y of the original the first term
in the free product is at least x−d+y by nullity, the second at least
n−d. After padding, a side of size z containing c expensive labels has
rank

    A = min(n+k, z, a+k+c) ≥ min(z,n+k) − d,

since z ≤ s+k+c. To supply two bases, give one side any unweighted
middle basis and all cheap labels. The remaining n middle labels have
rank at least n−d, so adding all k ≥ d expensive labels completes
the second basis.

The [padding inequality](../lower-bounds/SHUFFLE_BARRIER.md#hiding-the-direct-sum-in-a-highly-connected-matroid)
gives λ ≥ min(k,m). Here is why we lose only d across **both** sides.
Write R = n+k. If either side attains min(z,R), the individual bound
on the other suffices, since the two ideal ranks sum to R+m. Otherwise
both ranks take their third terms. The two middle ranks sum to at
least n and the expensive counts sum to k. Hence

    λ ≥ n+3k−R = 2k = R−d ≥ m−d.

For m ≤ n use min(k,m) ≥ (1−d/n)m. For m ≥ n use m−d.
Both guarantees are sharp for this construction. Take M with d coloops
and all other labels loops. The k cheap labels together with the d
loops of the dual have size n and rank k. The complement spans.

## Keeping almost all labels useful for prediction

The short reduction spends a constant fraction of labels on padding.
For noisy answers one can instead use the [shared construction](SHARED_PADDING.md)
with t packets M ⊕ M* and k ≥ 2n labels at each end. Now R = k+tn.
We have the stronger estimate

    2λ ≥ m + min(m,k−2n).

In particular k = 4n gives λ ≥ m/2 uniformly in t. So an expected
error fraction δ on **all** such half-expanding instances transfers
to δ(1+4/t) on arbitrary matroids by choosing a random copy and
undoing its polarity. One may fix t arbitrarily large without changing
the promised expansion. For δ < 5/32 this triggers
[thinned repair](../repair/THINNED_SQUARE.md) for exact optimisation.

To see the estimate, after the free factor and any number of packets
let B be the rank so far, x,y the two sizes and a,b their ranks.
Maintain the following inequalities.

    x+y+k = 2B
    a<x implies x+k ≤ 2a+n, and symmetrically for b
    if both sides are dependent, 2B + min(x,y) + k ≤ 2(a+b)+2n.

Initially both sides are independent. For a packet split into sizes
u,v with ranks c,f, we have u+v=2n, u≤c+n, v≤f+n and c+f≥n.
The left update is min(a+u,B+c), the right min(b+v,B+f).
The individual bound carries through addition or follows from
x+k≤2B and u≤2c+n on taking B+c. For the joint bound, if both
add, the minimum size grows by at most 2n and the rank sum grows
by 2n. In the mixed case a+u,B+f, dependence implies a<x, so

    2(a+u+f−n) ≥ x+u+k−2n

by v≤2f+n. The other mixed case is symmetric. If both take the
second term, twice the new connectivity is at least 2B, enough
since the new minimum size is at most B+n−k/2 and B≥k.

Finally add the k expensive labels split u,v, capping both ranks at
R=B. If one saturates, connectivity is the other rank. An independent
other side suffices immediately, and a dependent one has twice its
rank at least its final size plus k−n. If neither saturates and both
were dependent, apply the joint bound and min(x+u,y+v)≤min(x,y)+k.
If only the left was dependent, twice the connectivity is
2a+2y+2k−2B ≥ y+2k−n ≥ m+k−n. The symmetric case agrees,
and two independent sides give connectivity R.

There is also a padding-free variant for an input A already partitioned
into two bases of size p. Use A ▷ A*. Each factor has rank at least
half the size of every subset, by splitting it between the two bases.
The free product formula then gives λ ≥ m/2 by expanding the two
minima. In the mixed case a+u,p+f, twice the connectivity is at
least x+2u+v−2p = x+u. If both add it is at least 2p, and if both
take the second term it is also at least 2p. Pair the two given
bases with their complements in the dual to obtain two bases of the
product. Both copies carry the answer.

## Verification boundary

[HalfExpansion.lean](../../LinearMatroid/HalfExpansion.lean) checks
the median deficit, middle and padded rank bounds, joint cut bound,
relative loss, second basis calculation, the paired rank scan by
induction and the padding-free calculation. The inputs to these lemmas
are numerical rank constraints. The matroid constructions, greedy and
comparison simulations, projection and algorithmic consequences above
are mathematical arguments.

Run `python3 scripts/check_half_expansion.py` for an independent finite
check of the short embedding. It enumerates all 65 labelled matroids
on one through four labels with rank at most half, checks 470,480
oriented cuts, recovers the two supplied bases and tests answer
recovery for every original order.
