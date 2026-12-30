# Pay less for early records

[Recursive rebuilding](PREFIX_REBUILD.md) handles groups of bounded projected rank and even bounded local winner count.

We can remove **the entire colour bill** in [class scale](CLASS_SCALE.md).
One common random scan works even on the sparse classes that defeat
[first-hit rules](FIRST_HIT.md). We keep changing the representative.
A class of size q can make about log q changes. Charging full price
for all of them had been the obstacle.

The trick applies to any collection of adaptive threshold procedures.
For a proposed procedure that makes a positive transition at position
i with probability O(m/i), we can afford all the transitions, even
when the expected total is superlinear in m. There can be exp(O(m))
different proposals using different thresholds for the very same
label. Here m is the size scale of the sorted sample, about n/log n.

## The pointer

Use [the projected class construction](CLASS_SCALE.md#a-class-grows-through-the-winning-rows).
In a release Q guess the winning rows W. Work with the nonloop
parallel classes of the outsiders in N = Q/W. For a member y of
such a class let P(y) be the W rows cheaper than y and D(y) the
cluster of y after contracting just P(y) in Q.

On the true guess, whenever x is cheaper than y in the same class,

    D(x) ⊆ D(y).

Indeed the later W rows are independent over P(y) plus x and y.
Parallelism after contracting W therefore lifts to parallelism over
P(y), and the clusters coarsen as we contract more. This is the
[containment proof](../../LinearMatroid/ClassScale.lean) applied to
every pair, without requiring x to win.

Start with any pointer z in the class. When visiting y, ask

    Is z outside D(y)?

This is a single threshold against sorted W. Find the first prefix
length t at which z and y become parallel. For t = 0 the answer is
no, otherwise ask if y is cheaper than the t-th row. On yes set
z to y. On no leave it alone.

After every visit z lies in **all** clusters visited so far. On a
yes the new cluster must be contained in all the earlier ones,
since all of them contained the old pointer. In particular a yes
requires y to be cheaper than every previously visited member of
its class. At the end z lies in the cluster of the true cheapest
member. This suffices for substitution even if z is expensive.

## A comparison budget for random records

Consider L ≤ exp(Cm) states, each running its own deterministic
procedure on the same permutation of n labels. A visit in a state
is blank or tests the current label against a threshold from a
common sorted list. Both transitions can change future instructions.
The aim is to retain the genuine path of a benchmark state specified
before drawing the permutation. It may depend on the actual prices.

Number visits from 1. Take k with 4^k ≤ n < 4^(k+1). At positions
4^j ≤ i < 4^(j+1) put

    wᵢ = 2^(j−k),      τᵢ = (m/n)/wᵢ.

The two key estimates are

    Σ 1/wᵢ ≤ Σⱼ 3·4^j 2^(k−j) ≤ 6n,
    Σ wᵢ/i ≤ Σⱼ 3·2^(j−k) ≤ 6.

Suppose the benchmark has yes probability at most Dm/i at visit i.
Its expected **discounted** number of yes replies is at most 6Dm.
For the pointer procedure on at most Dm disjoint classes this follows
by conditioning on the unordered first i labels. Only the cheapest
label of each represented class could cause a change and the last
label is uniform. Include all n labels, using blanks elsewhere.

Run the [branching scan](ORDERED_RELEASE.md#branch-on-comparisons-we-did-not-make)
with the following modifications. Begin with equal weights summing
to one. At each visit measure masses in units of the total weight
just before that visit.

1. Process pending tests by decreasing threshold. Probe the last
   test of the shortest prefix with mass at least τᵢ. A yes resolves
   that entire prefix positively. Multiply its weights by 1−wᵢ/2,
   advance those states and repeat on the suffix, in the same units.
2. A no settles that test and all later tests negatively without
   changing weights. The earlier unresolved tests have mass below
   τᵢ. If no prefix qualifies all remaining tests are unresolved.
   This includes the case τᵢ > 1. Branch both ways on unresolved
   tests, giving **each** child twice the parent's weight.
3. Count wᵢ for every yes, guessed or known. Retire states exceeding
   A m cumulative charge, freezing their weights. Blanks cost nothing.

Let uᵢ be the unresolved mass, vᵢ the total mass settled by successful
probes. The total weight multiplier is at most

    1 + 3uᵢ − wᵢvᵢ/2 ≤ exp(3τᵢ − wᵢvᵢ/2).

A path with s skips has weight at least 2^(s−Am−1)/L because
1−w/2 ≥ 2^(−w) on [0,1] by concavity of the logarithm. One transition
can overshoot the cap by at most one. Following one descendant of
each initial state gives a total lower bound 2^(−Am−1). Since
Σ τᵢ ≤ 6m, it follows that

    Σ wᵢvᵢ = O_A(m),      s = O_(A,C)(m) on every path.

Every successful probe contributes at least wᵢτᵢ = m/n to the
first sum. There is at most one failed probe per visit. Hence the
scan costs O_A(n) comparisons **on every run**. There are still
exp(O(m)) paths, since only skips cause binary branching. On any
permutation we retain every genuine path within the cap. By Markov
the specified benchmark is lost with probability at most 6D/A.

This is a training pass. No skips are charged to the eventual answer
here. Use a separate ordinary validation pass with its own smaller
skip allowance. In particular no subset of the superlinear number
of updates needs to be guessed.

## Screening theorem

Keep the sampling, menu and validation of [class scale](CLASS_SCALE.md#screening-plans).
Use ℓ = ceil(log₂(2n)), p = K/ℓ, m = pn and the same overflow and
small input conventions. For each sampled plan let d be the number
of winning outsiders. In N put s equal to the number of distinct
nonloop classes seen strictly before the **last gap contributing
rank**, with s = 0 if d = 0. For fixed C allow all plans satisfying

    s ≤ C m.

For V* the maximum number of winning rows among these plans, zero
on overflow or an empty menu, we can certify at least

    E[V*]/p − εn

actual winners in expectation with expected O(n) comparisons. K must
be sufficiently large. There are no assumptions on cluster heights,
multiplicities, or the number of earlier gaps.

Indeed use the old first scan to find those s classes, then guess
their winning subset in at most Cm bits. Replace the colour guess
and class scan by the pointer pass on that subset. There are at most
d ≤ 2m classes to track even for a wrong guess (discard larger
guesses). The genuine benchmark is fixed given the sample and the
prices before drawing the scan permutation. Choose A large enough
that its failure probability times 2m is at most εm/4. The retained
pointers substitute for the early winners, so extend to full rank at
the last gap and validate exactly as before. All wrong paths remain
subject to validation. The [same-sample transfer](RELEASE_SCREEN.md#cashing-out)
gives the claim with the remaining tolerance. The fixed number of
stages variant also works by drawing a fresh permutation per stage.
One may alternatively pay log₂ binom(u,d) = O(m) to name all winning
classes among u nonloop classes and dispense with the last-gap test.

For example a uniform simplification of N gives s < d when d > 0,
since all nonspanning sets use fewer than d directions. Arbitrary
parallel extensions and arbitrary merger histories are allowed.

## A condition before sampling

Use the [original menu](RELEASE_SCREEN.md#a-sufficient-condition-without-auxiliary-data)
of reference bases B fixed before sampling. For a hidden X ⊆ B put
Q_X = M/(B−X), let d_X be the number of outsider winners, and let
Y consist of outsiders strictly cheaper than the last such winner
(empty for d_X = 0). Suppose

* d_X ≤ C n/ℓ, and
* Y admits a forest with at most C n/ℓ components. To each edge
  xy assign U ⊆ X such that x,y are parallel nonloops or both
  loops in Q_X/U. Require Σ_edges |U| ≤ Cn.

Then the expected number of certified winners is at least

    max over eligible B,X of |X| − εn.

Neither the forest nor X is given. In a binary representation in
row coordinates one may take the support of the XOR on X for U.
A long sequence of columns changing only one coordinate per step
therefore costs linear total length even if individual columns are
dense. The comparison bound makes no representation assumption.

**Proof.** Fix the best B,X. Take T = X ∩ S in the sample. Its
outsider winners are a subset of the original ones by release
monotonicity. Consequently all outsiders counted for s belong to Y.
The sampled N contracts at least X−T in Q_X. Each forest edge with
U disjoint from T still identifies its endpoints, allowing loops,
since further contraction preserves this relation. Delete every
edge meeting T in its assigned set. The number of surviving
components bounds s and has expectation at most Cn/ℓ + pCn.
Choose the constant in the screening condition large enough by
Markov, losing at most εm/4 expected score on nonoverflow samples.
The expected row count before this exclusion and overflow is at
least p|X| − d_X. Choose K sufficiently large and apply the theorem
with the remaining error budget.

**Caution.** Counting directions only after contracting the winning
rows of Q_X can give a false monotonicity statement. For unit rows
a,b,c,d,e use outsiders u = a+b+d, v = a, y = b, z = c over the
binary field. Price order is u,v,b,y,e,z,a,c,d. With all rows released
the winning rows are b,e and the early classes after contracting
them are represented by u,v. Now contract d before starting. The
winning row b is lost, e still separates the early outsiders from z,
and u,v,y represent three distinct early classes. The forest argument
uses only contractions guaranteed to remain available.

The proof does not supply a good reference menu for arbitrary
matroids. Even inside a sampled projection a large nonspanning flat
can contain far more than O(m) distinct directions.

[Lean](../../LinearMatroid/RecordScan.lean) checks the pointer invariant
for a nested family, the record implication, local accounting and
geometric identities. The probabilistic and screening arguments
are written proofs. [Tests](../../scripts/check_record_scan.py)
exercise binary projections, the splitting example and an exact
rational simulation of the branching scan with private partitions.
