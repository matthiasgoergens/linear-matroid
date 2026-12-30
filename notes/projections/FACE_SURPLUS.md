# How small a sample would suffice?

[Weighted Hall cuts](FACE_FLOW.md) allow different charges at the two ends of each improving transfer. For paired moves a path formula gives the exact worst movement score.

Here is a sufficient target for exact Las Vegas linear comparisons
on arbitrary matroids. We minimise with strict prices and charge
only price comparisons. The expectation is for each fixed input.

* Restrict attention to rank fractions ½ ≤ ρ ≤ 0.76 with
  r(X) ≥ (ρ−0.00000625)|X| for every X.
* Start at a fractional basis with every coordinate at least
  ρ−0.00000625. This is free.
* Pick a sample of ⌈n/100⌉ labels. Change only sampled coordinates,
  keeping a feasible fractional basis. Whenever one can move a tiny
  positive amount from a more expensive sampled label to a cheaper
  sampled label, draw an arrow.
* Make **all arrows incident to at most a fifth of the sample**
  in expectation. More precisely, the expected minimum number of
  labels hitting every arrow must be at most s/5 for sample size s.
  The algorithm need never name those labels.

The open step is doing this in expected O(n) comparisons. The choice
of sample can depend on the matroid and the comparisons. No randomness
or representativeness of the sample is needed. One can also use any
larger sample with the corresponding error budget.

This changes the [earlier target](FACE_WIDTH.md#how-to-use-an-imperfect-solver)
in two ways. A small positive fraction suffices, and we need the
algorithm over a range of densities. Errors here concern the
**remaining feasible improvements**. Even two wrong coordinates
can [leave a long chain](FACE_WIDTH.md#one-unit-can-destroy-the-face).

## A criterion in both directions

Let c be a convex combination of basis indicators. Let K be the
matroid of bases saturating every tight set U, meaning c(U) = r(U).
Write k for its rank function. The [face construction](FACE_VOTES.md#a-prediction-certificate)
works unchanged with fractions. Every contributing basis saturates
all these sets, so k(X) ≥ c(X). Define

    Δ = max_X (ρ|X| − k(X)) ≤ Σ_x max(ρ−c_x, 0).

Draw arrows on the entire ground set. There is an arrow x → y iff
y is cheaper and every tight set containing y contains x. Indeed
these are exactly the rank constraints that could block a small
transfer. Nonnegativity also follows from the rank constraints on
complements and the fixed total. The arrows are transitive. Let w be
the largest size of an antichain, a set with no internal arrows.

**Theorem.** Universal linear expected comparisons are equivalent to
being able, for every ½ ≤ ρ ≤ ⅞, to produce a fractional basis in
expected O(n) comparisons with, for some absolute δ > 0,

    E[(1−ρ)w − Δ] ≥ δn.                                      (1)

The same equivalence holds using the sum of coordinate deficits
instead of Δ. For necessity take the indicator of the exact optimum.
There are no arrows, K has just one basis and either penalty equals
ρ(n−r). The margin is (1−ρ)²n ≥ n/64.

### Turning width into a smaller optimisation problem

For any antichain A let P consist of all successors of its members.
As in [face width](FACE_WIDTH.md), form

    I = {x in A : k(P+x) > k(P)},   Q = P ∪ I,   L = P ∪ (A−I).

P is disjoint from A. Q is closed under arrows. The labels of A
are pairwise separated by tight cuts across which K splits, so
k(Q) = k(L)+|I|. Choose a K-basis B meeting Q in k(Q) elements.
Contract C = B−Q and delete D = E−(C ∪ Q).

**Every deletion is a certified loser after contraction.** For y in D
each label x in its fundamental circuit support at B respects the
tight-set condition for x → y, since B−x+y is a basis of the original
matroid. If x lies in Q it must be cheaper than y by closure.
Thus C together with the cheaper labels in Q spans y. This also
shows that every greedy winner in the remaining problem wins in the
original. At its price, all earlier deleted labels are already spanned
after contraction, and undoing contraction can only help a rank gain.

The remaining rank is k(Q). At the parent density the exact profit is

    ρ(|C|+|D|) − r(C) = k(Q) − ρ|Q|
      = k(L) − ρ|L| + (1−ρ)|I| + ρ|A−I|
      ≥ (1−ρ)|A| − Δ.                                         (2)

Only the deficit on L actually matters. The contraction is provisional.
No label of C has been asserted to win.

Use the [bipartite cover algorithm](FACE_WIDTH.md#how-to-use-an-imperfect-solver)
to obtain an antichain of expected size at least w−εn, conditional
on the chosen c and actual input. The guarantee follows from expected
cover size at most (1+ε)(n−w). Compute P by shared set maxima.
These steps use expected O(n) comparisons for fixed ε and certify
the result on every run.

Apply the [power surplus test](../prediction/POWER_SURPLUS.md) with
exponent h ≥ 4/δ, h ≥ 2, and b ≥ 8h. Its price θ is at least ρ−1/h.
Using ε ≤ δ/4 loses at most δn/2 in total including the price change.
The remaining margin pays a fixed positive price per comparison,
also under any prior. One remaining block suffices. This proves
sufficiency. In fact only the promised instances of that test matter.

### Why the sample target works

Fix constants 0 < α ≤ 1 and 0 < σ < 0.24. Set η = ασ/64.
Take h ≥ 1/η and b ≥ 100h in the same test. Its promises give
ρ ≤ 0.76 and r(X) ≥ (ρ−η)|X| everywhere. Start every coordinate
at ρ−η and increase coordinates up to tightness one at a time.
Tight sets are closed under union by submodularity, so at the end
the total is r. This is a fractional basis by the matroid base
polytope description (also immediate by maximising any linear
functional by greedy on its successive level prefixes).

Let s ≥ αn, and require E[d] ≤ (1−ρ−σ)E[s], where d is the
minimum number of sampled labels hitting all internal sample arrows
after the changes. Then w ≥ s−d. Outside the sample the sum of
deficits is at most ηn. The sampled mass is unchanged and hence
at least ρs−ηn. Since max(ρ−x,0) ≤ ρ(1−x) on [0,1],

    Δ ≤ ρ(1−ρ)s + 2ηn,
    (1−ρ)w − Δ ≥ (1−ρ)((1−ρ)s−d) − 2ηn.

The expected margin is at least (0.24ασ−2η)n. Both the price
discount and the antichain approximation can cost at most ηn each.
Take α = 0.01 and σ = 0.04 for the opening example.

Sorting just this sample still costs Θ(n log n) in the worst case.
A recursive invocation also needs a separate cost argument. The
criterion does not supply a linear-cost sample solver.

## Exact value after the anchor tests

For the [sorted anchor experiment](../ideals/ANCHOR_RADIUS.md#price-each-outcome-exactly)
fix any outcome of its prescribed tests, with conditional radius R.
The layer construction gives a closed cut in the sense needed above
(no improving fundamental exchange leaves Q). Its calculation gives
2k(Q)−|Q| = r−R. Hence the maximum possible value of twice the
remaining rank minus the remaining size, for a single common
contraction and certified deletion, is **exactly r−R**.

Indeed, the two slot witnesses have optimal bases at distance 2R,
so they share only r−R winners. Any common remaining problem of
rank j on m labels lifts j winners for each order. At least 2j−m
must coincide. This proves optimality for this transcript and this
score, without assuming that every transcript admits such a cut.

## Formal scope

[FaceSurplus.lean](../../LinearMatroid/FaceSurplus.lean) checks the
support-to-loss implication, the discounted profit inequality and
sample arithmetic. [FaceWidth.lean](../../LinearMatroid/FaceWidth.lean)
checks closure and separated rank increments. The polytope argument,
probability and composition of the comparison algorithms, and the
anchor corollary are written proofs.
