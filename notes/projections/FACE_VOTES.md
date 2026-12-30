# Recover the split votes and price a whole face

[One comparison per outsider](../ideals/ANCHOR_RADIUS.md) attains the exact minimax error even against predictors given all slots among sorted anchors.

[Approximate samples](FACE_WIDTH.md) extend this to any feasible counts
and show why even one misplaced unit can spoil the guarantee.

In [half votes](HALF_VOTES.md) solve a sample S of s labels on a
matroid partitionable into two bases. Suppose w sampled labels split,
winning one copy each. The previous rule abstained on these labels.

**New bound.** With the same comparisons we can give a definite
membership prediction Q for every label. On every run,

    |Q △ G| ≤ (n − s − w)/2,                                  (1)

where G is the greedy basis. There is a computable certificate which
can be stronger still. In particular, every split adds one guaranteed
unit to the score (correct minus wrong). No answer on a split label is
assumed to be correct individually.

This matters when charging for the sample. Large numbers of splits are
also favourable for [count repair](../repair/COUNT_REPAIR.md), since
the forecast of one winning copy on each sampled label then has
absolute error exactly s−w. Below we give the resulting tradeoff and
a way to optimise the certificate for an arbitrary matroid.

## A prediction certificate

In any matroid M of rank r choose a family T of sets **simultaneously
saturated by some basis**, meaning |B ∩ U| = r_M(U) for each U in T.
The true optimum need not saturate them. Call K the matroid of all
such bases and k its rank function. This is the face where the chosen
rank inequalities are tight. All this information is unweighted.

For completeness give each label an artificial score counting the
chosen sets that contain it. The maximum-score bases are exactly the
simultaneous saturators, since the sum of the individual upper bounds
is attainable. Thus K is the direct sum of ordinary slices at successive
score levels, contracting higher levels and deleting lower ones.
Indeed greedy fills each level prefix to rank, and conversely this
suffices for maximum score. Also K splits across every U in T since
all its bases have the same count there. In detail k(U) + k(E−U) = r
by extending independent sets on either side, hence the two sides
are additive by submodularity.

Draw a potential arrow x → y whenever every chosen set containing
y contains x. **Activate it when y is cheaper than x.** The active
relation is transitive. Call Q closed if every active arrow starting
in Q ends there. Then

    |G ∩ Q| ≥ k(Q),       |Q △ G| ≤ D(Q) := r + |Q| − 2k(Q).     (2)

Choose a K-basis B maximising |B ∩ Q|. Every exchange in M at B
respects every saturated cut, so no improving exchange can leave Q.
Contract the rows B−Q and restrict to Q. This has rank k(Q) and
[all its winners lift](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block).
This proves (2). In particular, the proof uses just one ordinary
basis chosen **after** Q is known.

## Rounding the sample

Take T to be all cuts with c(U) = 2r_M(U) for the lifted count
vector c of [half votes](HALF_VOTES.md#algorithm). Both colour bases
saturate them. Consequently 2k(X) ≥ c(X) for every X. These active
arrows are exactly the improving transfers at c. In particular none
joins two sample labels.

Let P be the frozen labels receiving arrows from S. Optionally include
all neutral frozen labels too. **Every** P ∪ A for A ⊆ S is closed,
by transitivity and absence of sample-to-sample arrows. The two sets
of frozen votes are found by batched extrema as before.

Compute the following using only ranks.

    I = {x in S : k(P+x) > k(P)},      Q = P ∪ I.

Two labels in S must be separated by a cut of T, or the dearer
would have an active arrow to the cheaper. K splits across this cut,
so adding either label never affects the other's marginal, even
over an arbitrary context. Thus for every A ⊆ S,

    k(P ∪ A) = k(P) + |I ∩ A|.

A full sampled label is a coloop in K since its singleton is tight.
An empty one is a loop in K since its complement is tight and has
rank r. So this rule retains the old definite sample votes.

There are f = (s−w)/2 full labels and as many empty labels because
c(S) = s. Say I contains j of the w split labels. On the opposite
choice L = P ∪ (S−I) we have

    2k(P) = 2k(L) ≥ c(L) = |P| + w − j.

Now k(Q) = k(P)+f+j and |Q| = |P|+f+j. Substitution in (2) gives
2k(Q)−|Q| ≥ f+w = (s+w)/2, proving (1).

For example on disjoint parallel pairs, release one label in each
pair. Every sampled label splits. The projected counts are known
without comparisons, and one comparison per pair gives an exact
prediction. No rounding randomness is needed.

## An unconditional optimisation theorem for a supplied face

There can be better closed sets than the two choices above. Fix
ε > 0. Given T, we can return a closed Q in expected O_ε(n)
comparisons satisfying

    E D(Q) ≤ min over closed X of D(X) + εn.                   (3)

This holds on each strict order, for any rank, with no sample solve.
The actual value D(Q) is always known. If T was chosen after earlier
comparisons the guarantee holds conditionally. We can also keep a
previous closed answer whenever it has a better certificate.

Group labels into atoms by identical membership in T. K is additive
across these atoms by the cut splitting property. Within each atom
a closed set is a price prefix, since both potential directions are
available. Therefore we can **approximate the rank objective by one
linear objective simultaneously on all closed sets**.

In an atom of size m use selection to form consecutive unsorted
buckets of size at most max(1, floor(εm/8)). For 0 < ε ≤ 1 this
takes O_ε(m) comparisons, including when the buckets are singletons.
Compute k on the bucket boundaries in this atom. In each bucket mark
as many labels positive as its rank increment, arbitrarily, and mark
the rest negative. The overall positive set B has size r. For every
closed X,

    | |B ∩ X| − k(X) | ≤ εn/8.

Only one bucket per atom can be partial, and a singleton is never
partial. This argument needs no uniformity of the slices. It follows
that |B △ X| approximates D(X) to within εn/4.

Consider only active arrows from B to its complement. For every
closed X its disagreements with B cover all these arrows. Conversely,
given a cover, take the uncovered positives and all their active
successors. This is closed by transitivity and contains no uncovered
negative. Thus the minimum Hamming distance equals the minimum
bipartite cover size. Use the [near-minimum cover](../certificates/PIVOT_DESCENT.md)
with relative error ε/2, then one batch of maxima to compute the
closure. Specifically, for each possible recipient test whether the
dearest uncovered positive potential donor is dearer than it.
The expected excess in Hamming distance is at most εn/2. Applying
the approximation twice proves (3).

At one extreme T can be empty, giving just the best price prefix.
At the other take all tight sets of a single basis B. On its rows
and outsiders, the potential row-to-outsider arrows are exactly the
fundamental exchanges. Indeed a forbidden swap is witnessed by the
closure of the other rows. The objective is now Hamming distance
to B. Intermediate faces permit the comparison algorithm to use an
entire family of bases at once.

## Comparison budget and open step

* On two-base instances it suffices to find and solve samples with
  E[s+w] ≥ 0.653n in expected O(n) comparisons. Apply the
  [padding and ticket calculation](HALF_VOTES.md#finding-a-sample-from-ranks).
  Thus when most sampled labels split, a sample just over a third
  of the ground can suffice.
* For example, let H = 1+log* n and L = H log₂²(2H). If the
  expected sample size is at least 0.33n and E[s−w] is
  O(n/(L log₂(2L))), [repeated-key repair](../general/KEY_SEAL.md)
  pays for the solve in expected O(n) comparisons. The score target
  then holds for large n. Neither w nor a list of splits is required
  in advance. Occurrences use the same key with public ties.
* Directly on arbitrary matroids, it suffices to prepare T at
  expected linear comparison cost with E min D ≤ (0.174−δ)n for
  any fixed δ > 0. Take ε < δ in (3) and apply
  [ticket replay](../repair/TICKET_REPLAY.md).

We do not have a universal preparation theorem. In particular a large
uniform matroid can have at most one split on any sample, even though
selection solves it outright. This is why the cost of solving the
sample and the value of its certificate need to be optimised together.

## Checks

[Lean](../../LinearMatroid/FaceVotes.lean) proves the rank certificate
from support and saturation hypotheses, independence of the sampled
marginals from the separating cuts, the bonus arithmetic, the cover
and closure implications and a bucket error bound. The construction
of K, algorithmic composition and complexity proofs above are written.

[Exhaustive test](../../scripts/check_face_votes.py) uses all 405
labelled six-element binary rank-three matroids admitting two disjoint
bases, all samples and both neutral choices. It checked 213,177 closed
sets over 6,750 projected count vectors and 51,840 roundings. Of those,
38,340 had a sampled split and 9,540 improved strictly on (1) by (2).
