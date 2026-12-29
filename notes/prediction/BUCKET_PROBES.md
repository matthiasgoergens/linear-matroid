# Testing approximate bases with an unsorted sample

[Reserve buckets](RESERVE_BUCKETS.md) turn a small gap on complementary
bases into a prediction from disjoint local problems and characterise
the gap by aligned minors up to a sharp factor of two.

How much does it cost to leave ties in our sample? For two proposed
bases there is a precise answer up to a factor of two. Give each
outsider a bucket. Within each bucket, first let one proposal choose
the order most favourable to it, then let the other do the same.
Minimise the **sum of their errors** over bucket assignments. Call
the result δ. We can pack between δ/2 and δ units of reliable
comparison weight against the bucket boundaries.
The [fixed point](STABLE_PROBES.md#buckets-and-menus) gives the
lower bound with unit probes, one per chosen outsider.

Small δ gives a structural certificate **at both ends**. There are
bases close to the two proposals with long triangular patterns in
their exchange relations, provided the buckets are small. This extends
[block conflicts](../boundaries/BLOCK_CONFLICTS.md) to menus in which
even the best proposal may contain mistakes.

## The comparison bound

Write e(A,B) = |A−B| for exchange distance. Given L candidate bases
on n labels, put h = k + ceil(log₂(2L)), where k is an allowed
exchange error. Fix 1 ≤ s ≤ n. Consider just pairs at distance at
least 64nh/s. For each pair contract the intersection and delete
everything outside its union. Reuse A,B for the resulting disjoint
bases.

Define p(A,B) by looking at every basis D of this minor with
e(A,D) < 16h. Take the longest sequence of distinct rows aᵢ in A ∩ D
and distinct columns xᵢ in B − D for which

* D − aᵢ + xᵢ is a basis,
* D − aⱼ + xᵢ is dependent for j > i.

Let p be the maximum over the designated pairs of
min(p(A,B), p(B,A)), or zero for no pairs. Thus just one end per
pair needs a useful bound.

**Theorem.** Deterministic comparisons suffice to retain every
candidate within k of the minimum basis and reduce the remaining
exchange diameter below 64nh/s at cost

    O(n + s log(2 + ps/h)).

All searches on unweighted structures are free. Take s = ⌈64h/ε⌉
when this fits. For fixed ε in (0,1) the cost becomes
O_ε(n + h log(2+p)) for diameter below εn. Given a near candidate,
any survivor has error at most k + εn. Alternatively, if s would
exceed n one can use s = n with the original diameter bound.
The theorem makes no promise of a small p for arbitrary menus.

## What the boundaries can tell us

Fix a pair in its rank d minor M. Write X = B, let Y be m sampled
labels in A, and put Z = A−Y. The anchors Y are in ordered buckets
0,…,b−1, possibly empty. A scenario u gives each x in X a bucket.
Forget everything else, including any known order on Z. Use two scans.

* In M/Z put Y before X within each bucket. Let W(u) be the winning
  outsiders X and f(u) their number.
* In M restricted to X ∪ Y put X before Y within each bucket.
  Let H(u) be the losing outsiders and g(u) their number.

Break remaining ties in public order. These are the minimum errors
for A and B separately given only the bucket assignments on X ∪ Y.
Indeed [local completion](LOCAL_LIST.md#the-best-completion-of-a-local-order)
lets us put Z first for A and last for B. Moving anchors earlier
maximises the number of winning anchors by diminishing returns,
and moving them later minimises it. Counts within a consecutive group
are rank increments. In particular the two minima lower bound the
respective errors in the original problem, even if extra information
rules out the optimistic completions.

Put δ = minᵤ(f(u)+g(u)). For x in X and 1 ≤ i < b assign a
nonnegative weight w(x,i) to asking whether uₓ < i. Require for
every u that

    Σ_{uₓ < i} w(x,i) ≤ f(u),     Σ_{uₓ ≥ i} w(x,i) ≤ g(u).

The maximum total weight is at most δ by adding the two constraints.
Each x has mass at most one by putting it first and all other outsiders
in the last bucket, where Y already spans M/Z.

**Lower bound.** The [fractional packing argument](FRACTIONAL_PROBES.md)
still works. W avoids the last bucket, and H avoids the first since
X is independent. For any two scenarios u,v,

    f(v) ≥ |{x in W(u) : vₓ ≤ uₓ}|,
    g(v) ≥ |{x in H(u) : vₓ ≥ uₓ}|.

For the first inequality scan the indicated outsiders and the winning
anchors of v in the first scan's u order. Each outsider won against
a superset of its predecessors. For each anchor the selected outsider
predecessors also preceded it in v, and the anchor order is unchanged.
Thus all are independent. The second inequality follows by reversing
the second scan in the dual of the restriction.

Give the two families of constraints dual multipliers αᵥ and βᵥ.
For each x choose uₓ as the largest boundary i with
Σ_{vₓ ≥ i} βᵥ ≥ 1/2, defaulting to zero. Each x in H(u) thus
receives at least half a unit from scenarios moving it weakly later.
For x in W(u) apply dual coverage at i = uₓ+1. It receives at
least half a unit from scenarios moving it weakly earlier. Summing
the two counting inequalities with their respective multipliers gives
dual cost at least (f(u)+g(u))/2 ≥ δ/2. Finite LP duality proves
the claim. This includes b = 1, where both minima are zero.

## How ties hide exchanges

Fix a scenario. In either scan's matroid, write P for everything
in earlier buckets and U,V for the current anchor and outsider sets.
Define the loss in this bucket by

    λ = r(P ∪ U) + r(P ∪ V) − r(P) − r(P ∪ U ∪ V).

This is exactly how many more anchors win if placed first instead
of last. It lies between zero and |U|. Write Λ₁ and Λ₂ for the sums
in the two matroids. For either fixed tie convention a winning anchor
after contracting Z also wins without contraction. Hence

    m − f − Λ₁ ≤ g,      m − f ≤ g + Λ₂.

When Z is empty both inequalities are equalities.

Complete the first scan's basis with Z to obtain D at distance f
from A. Every bucket of positive loss supplies a triangular entry.
Indeed the selected prefix spans P. In the bucket the selected
anchors form a basis of U modulo P, then the selected outsiders
extend it. The latter alone have rank λ less than V modulo P.
Choose an outsider raising their rank modulo P. Its fundamental
circuit in D must use a selected anchor of this bucket, since the
prefix including Z and the selected outsiders do not span it.
It cannot use any later element since D through this bucket already
spans it. This is the required exchange and all the required zeros.
The second scan gives a basis at distance g from B. Interchanging
the roles of anchors and outsiders gives the same conclusion there,
using Λ₂. All exchanges in the restriction are exchanges in M
since X already has full rank.

Thus if f+g < 16h and each bucket has at most q anchors, then

    m − f − g ≤ q min(p(A,B), p(B,A)).

The bases witnessing the two triangular patterns need not coincide.
This is why the parameter looks at nearby bases.

## One partition for the entire menu

Orient each designated pair arbitrarily. By the hypergeometric tail
bound an s-sample misses the target m ≥ 32h for a given A−B with
probability at most exp(−8h), since the mean is at least 64h.
A union bound over at most L² pairs gives a suitable sample, found
by structural search. Stop immediately if there are no pairs.

Set b = max(2, ⌈ps/(8h)⌉). If b ≥ s, sort the sample and use
[sorted probes](FRACTIONAL_PROBES.md) directly. Otherwise partition
it into b balanced ordered buckets by recursive median selection
in O(s log b) comparisons. For example, prescribe bucket sizes
differing by at most one and split at the middle bucket boundary
by linear selection at each node. Find the largest label in each
bucket. A label's bucket is the number of nonfinal maxima strictly
cheaper than it, including for labels outside the sample. Thus a
boundary query compares with a real label, and equality of identities
is free. The packing proof allows more scenarios than may be realisable
when a boundary itself belongs to X.

Now q ≤ ⌈s/b⌉ ≤ 2s/b, so pq ≤ 16h. A scenario of cost below
16h would have m−f−g > 16h, contradicting the triangular bound.
Hence each pair has at least 8h units of comparison weight. In the
sorted case m/2 already suffices. All pairs use the same ordered
list of comparison targets in either case.

Apply the [ticket argument](FRACTIONAL_PROBES.md#resolve-many-pair-tests-with-one-comparison)
unchanged. A live pair has spent at most 2k total, leaving at least
6h. Comparing one outsider to a weighted median boundary resolves
at least half the requested mass on it. With total ticket weight T
one can thus resolve at least 3hT/n weighted mass in a step. The
ticket update costs O(n) comparisons overall, and charges never
eliminate a centre of error at most k. This proves the theorem.

## Checks and limits

[Lean](../../LinearMatroid/FractionalProbes.lean) proves the scaled
dual bound with separate boundary count and gap (`dualGap`) from
the witness hypotheses. It also proves the first rank loss inequality
summed over buckets and its threshold consequence (`bucketGap`,
`gapOfFewTies`). The exchange construction, scenario interpretation,
LP duality and algorithmic analysis above are written proofs.

[Exact checks](../../scripts/check_bucket_probes.py) enumerate 7,280
programmes for the same six-element binary tables as the sorted test,
including empty buckets, and 34 more for the uniform rank-three
matroid. They verify rational primal and dual optima, the counting
inequalities, both loss bounds and triangular witnesses on both sides.
In the binary runs 4,472 gaps were zero. For instance with independent
private pairs, placing each outsider with its partner hides every
exchange. The bound above does not yet give arbitrary matroid optimisation in
linear comparisons.
