# Learning where to compare from sampled trees

[A random level](../lower-bounds/LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](../packets/SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

[Choosing rivals after sampling](TREE_REPLAY.md) gives a constant
number of adaptive tester runs for certain random tree distributions.
The matching can change with the sample. The general case remains open.

[Recursive rival discovery](../rivals/RIVAL_RECURSION.md) allows fresh
linear-cost tester runs on ordinary inputs if repeated priorities
save a logarithmic factor raised to any fixed power greater than one.
Geometrically shrinking comparison batches suffice for the cost bound.

A rival pair can depend on an unknown contraction. Suppose we have a
randomised procedure that looks at weights and suggests a grouping of
labels, represented by a binary tree. How often must we run it?
Enumerating its output distribution for free would be cheating. Its
probabilities depend on comparisons we haven't made.

Here is a reduction using **O(log(2 + log* n)) runs** and O(n)
additional expected comparisons. It allows a different tree on every
run. Even the procedure itself can be a mixture. The main open question
is whether linear preliminary work can make a good distribution cheap
to resample. We show why paying for that work on every draw is a problem.

## What a test gets to do

Use the [tree score](TREE_PACKING.md) with one change. The tester can
make comparisons on the true strict order P before returning its tree
T on a subset of the n labels. Given a matching J of pairs x < y in P,
the scorer sees everything and counts the maximum number of those pairs
it can [route](TREE_SLOTS.md) on T with k prices per directed edge.
Equivalently it can draw a graph of true inequalities on T and count
the arcs in J that appear. Across each oriented cut, any list of k+1
crossing arcs xᵢ → yᵢ must have a cross arc xⱼ → yᵢ with j > i.
Extra true inequalities are allowed. Write s(T,P,J) for the score.

**Prediction theorem.** Fix k ≥ 1 and 0 < ε < 1. For every tester
there is a learner that returns a basis B of any given matroid. Write
H = 1 + log* n. For each P, if the tester costs c(P) comparisons in
expectation, the learner uses in expectation

    O_{k,ε}(n + c(P) log₂(2+H)).

There is an associated order Q with B = greedy(Q). The learner need
never find that order explicitly. For each fixed P,

    E_learner [ max_J E_fresh T s(T,P,J) ] ≤ εn,

where J ranges over all matchings of pairs reversed between P and Q.
In particular we can use a [feasible exchange matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
of the disagreements between greedy(P) and B. The matching may depend
on the entire prediction run. It must be common to the fresh trees.
The scoring graphs can be chosen separately on each fresh tree.

**Sufficient condition for exact optimisation.** Suppose on each
problem used by [fresh repair](../repair/PREDICT.md), including dual minors, we
have a tester with the following guarantee for every P,Q. Some such
matching has expected score at least

    β ( |greedy(P) − greedy(Q)| − n/512 )

for a constant β in (0,1]. Take ε = β/512. Expected misses are at most
n/256. Thus tester cost O(n/log₂(2+H)) gives expected linear comparisons
for exact optimisation. O(n) tester cost gives O(n log₂(2+H)) by the
same geometric recursion. A deterministic tester returning one fixed
tree per input only needs one run, since its output can be reused.
More generally the same holds if a single preliminary computation
makes the distribution freely sampleable.

## How adaptivity helps

Take the [hidden translation](../adaptive-tests/SHIFT_PAIRS.md) with r = 3^d and n = 12r.
Choose the shift uniformly and consider the r consecutive target pairs
of multiplier 1, reversing just those pairs for the other order. On
this promise the exchange matching on these differences is forced
by the private pairs after contraction. After 2d selector comparisons
the tester can make each pair siblings and score r even at k=1.

Every order-independent tree scores O(√(kr)) in expectation, even
with arbitrary extra true arcs. Restrict to the 2r targets, inheriting
the cut bounds. Partition into blocks smaller than 2t by at most 2r/t
cuts. Over all shifts combined at most 2rt internal pairs can count,
since each pair occurs for only one shift. Each cut admits at most k
external pairs per direction per shift. Consecutive pairs require
distinct gap prices. Thus the mean is at most 2t + 4kr/t. Take
t = ⌈√(kr)⌉. This strengthens the [fixed layout obstruction](../rivals/RIVAL_SHIFTS.md)
for this test. It says nothing about arbitrary orders on this matroid.

## Linear information can be necessary even for a weak test

In fact the sufficient condition above **cannot** hold universally
with sublinear total tester cost. Fix k and β. Use m independent
copies of the example with a sufficiently large **fixed** r. Concatenate
the orders, using independent uniform shifts and fixed orientations.
Reverse all mr designated pairs for Q. There are no other reversals,
and the basis difference has size mr. The required expected score is
at least γmr where γ = β(1−12/512).

Fix one output tree. Its score is bounded by the sum of the best
scores on its restrictions to individual copies. Indeed restrict
the scoring graph too, preserving each inherited cut inequality.
These bounds are independent random variables in [0,r] with means
at most γr/8 by choosing r large enough. Thus by Hoeffding the
chance of scoring at least γmr/2 is at most exp(−2m(3γ/8)²).

Fix tester coins. Outputs reached in at most a comparisons number
at most 2^a. Union bound and then average over coins. For a sufficiently
small positive constant times m, rounded down, the chance of both
stopping by a and scoring at least γmr/2 is exponentially small.
But expected score γmr or greater requires probability at least γ/2
of reaching that threshold, since the score never exceeds mr.
Consequently the mean cost is Ω(m) = Ω(n), even for this prior.

This obstruction concerns the cost of the **first** tree. In the
example the selector answers can be cached, and every subsequent
draw is free. In general if an initial random transcript costs A
in expectation, apply the theorem conditional on that transcript.
For the reduction require the score guarantee for every Q conditional
on each initial transcript (an average over transcripts for fixed Q
can fail when Q itself depends on them). Expected cost becomes

    O_{k,ε}(n + A + c log₂(2+H))

with c the mean incremental cost per independent draw. Thus A = O(n)
and c = O(n/log₂(2+H)) remain a possible route. The independent-copy
argument explains why a theorem asking for A = 0 would be too strong.

## Sampling the unknown distribution

Fix P for the analysis. Fresh trees are independent draws from a
distribution a. Use a(T) as tree weight in [shared representatives](SHARED_REPS.md).
We give the changes in detail. Use a public convention for partitioning
each possible tree, including trees never sampled.

Start U(x) = D(x) = x, keeping certified links x ≤ U(x), D(x) ≤ x.
Missing U and D mean +∞ and −∞ respectively and stay missing.
At stage j starting from 1, set

    p = 2^((j−1)³),   b = 2^(j³),   α = ε/4,
    Lⱼ = ⌈4b ln(256·2^j/ε)⌉,   tⱼ = ⌈1024 k b Lⱼ 2^j/ε⌉,
    qⱼ = ⌈256 j²/ε⌉,   hⱼ = ⌈ln(256·2^j tⱼ/(εα))/α⌉.

Stop before the first stage with p ≥ B₀ = H³. If J₀ stages run,
J₀³ = O(log₂(2+B₀)). We may assume 2b ≤ n throughout, sorting the
input for the finitely many smaller sizes, since b ≤ B₀⁸ for j ≥ 2.
At scale j cut residual subtrees as they reach tⱼ leaves, including
all larger scale cuts as well, as in [nested partitions](SIMULTANEOUS_PACKS.md#choosing-the-scales).
Blocks only grow, have fewer than 2tⱼ leaves, and use at most 2|T|/tⱼ
cuts by geometric growth. Start with singletons.

* Draw a single pool of h_{J₀} independent trees. At stage j use the
  first hⱼ. For every ordered pair x,y sharing a block in any of them,
  compare U(x) with D(y) if finite, **before** changing either map.
* Retain old finite upper keys used by more than 2b labels, plus a
  uniform sample of ⌊n/(2b)⌋ distinct old finite upper keys, capped
  at all available keys. Draw qⱼ fresh trees shared by all labels.
  Move U(x) to the least retained U(z) ≥ U(x) offered in any of these
  trees, where z shares x's block. A tree missing x offers nothing.
  Always include U(x) itself if retained. Use +∞ for an empty choice.
  Move simultaneously, certifying the links by comparisons.
* Do the reversed operation on D with fresh samples.

Each map starts the stage with at most n/p keys and ends with at most
n/b by counting heavy keys and sample size. Unless all keys are taken,
the sample fraction is at least 1/(4b). All pair requests can be
specified before updating the maps, including all pairs of candidates
for each extremum. There are O(n(hⱼ tⱼ + (1+qⱼ tⱼ)²)) requests on
at most 2n/p keys. The [set maxima bound](../../THEORY.md#verification-and-sampling)
on two-element sets costs O_{k,ε}(nj³/p) expected comparisons, summable.
The number of tester runs is h_{J₀} + 2 Σ qⱼ = O_{k,ε}(J₀³).

## Two ways a pair can escape

First control the maps. On each tree charge label occurrences at
cost a(T), ignoring charged endpoints thereafter. For any scoring
graphs keep U(x) < D(y) on live arcs between different blocks.
This starts true. Growing blocks only removes obligations. The
[three charges](SHARED_REPS.md#why-the-shared-maps-work) per upper
pass now have the following bounds.

1. Charge if a tree offers a strictly better value than the new
   upper key. Conditional on the past and retention, a fresh tree
   is strictly best among qⱼ+1 independent draws with probability
   at most 1/(qⱼ+1). Sharing draws across labels is harmless by
   linearity. Expected cost ≤ n/(qⱼ+1).
2. In a block list distinct old finite keys from U(x) upwards.
   Charge if the first Lⱼ exist and all miss the sample. The lists
   are fixed before retention. Expected cost ≤ n exp(−Lⱼ/(4b)).
3. Charge each remaining violating source, picking one live external
   witness per source. Its old key was light and fewer than Lⱼ
   distinct block keys lie from that key up to but excluding D(y).
   Otherwise a retained offer would have preserved the inequality
   or one of the first two charges applies. Group witnesses by first
   directed cut leaving the block. In increasing order of distinct
   source keys, every Lⱼ-th witness forms a triangular list. A later
   source pointing to an earlier target would force its old key below
   that target's D by the old invariant, contradicting the interval
   bound. Thus each directed cut costs at most k Lⱼ · 2b labels.
   Total weighted cost ≤ 4n k Lⱼ · 2b / tⱼ.

Use the transpose and reversed order for D. The first two charges are
graph-independent and the third bound is pointwise. Their total W,
using the numerical bound for the third, satisfies E W ≤ εn/4 by
summing both passes using Σ 1/j² ≤ 2 and Σ 2^(−j) = 1.

Next control missing comparisons. For each distinct ordered pair e
let fⱼ(e) be the probability it shares a block at stage j in a fresh
tree, starting with f₀ = 0. The learner never computes this number.
At the first j with fⱼ(e) ≥ α mark e missed if the pool prefix has
no such tree. At most 2ntⱼ/α pairs can first qualify at j by summing
block sizes. Each misses with probability ≤ exp(−α hⱼ). The expected
number M of missed pairs over **all** stages is at most εn/128.
The thresholds depend only on P and the tester law, so reusing the
pool and choosing J afterwards are both safe.

## Stop without sorting

Freeze the preparation transcript, including all tester comparisons.
Write v ≼ z for reflexive transitive reachability in it. Use the key

    g(z) = max { D(v) : v ≼ z }.

Order by g, breaking ties by a public topological sort of the frozen
transcript. This defines Q. Predecessor sets are nested along known
inequalities, so Q extends the transcript. Also D(z) ≤ g(z) ≤ z in
true order. In particular U(x) < D(y) forces g(x) < g(y) whenever the
upper link is finite. This is the reason to propagate lower bounds.

Compute all maxima in O(n) expected comparisons by set maxima. There
are at most n/B₀ + 1 distinct keys including bottom. Split each key
into consecutive chunks of at most B₀ labels in tie order, giving
m = Θ(n/B₀) formal keys. Comparisons within an original key are free.
Compute greedy(Q) by the [repeated-key solver](../packets/PACKET_RATE.md) in

    O(m H log₂²(2H+n/m)) = O(n)

expected comparisons. This uses only the rank bound n. Q need not
respect comparisons made **after** freezing, including those used
to compute the maxima. We make no posterior claim for Q.

For a realised matching J choose maximising graphs on every tree.
Let cₓ be the total mass charged at x and l(e) the mass of graphs
containing e. For each reversal e = (x,y) outside the missed set,

    l(e) ≤ α + cₓ + cᵧ.

Otherwise, just before the first threshold, less than α mass was
already internal. Some live external arc had U(x) < D(y), so the
pool comparison certified x < y, impossible in Q. If the threshold
never occurs, use the same argument at termination. A live external
arc then forces g(x) < g(y). Each missed pair costs at most one.
Hence the fresh expected score for any such J is at most

    Σ_{e in J} l(e) ≤ α n/2 + W + M.

This proves the theorem even with the maximum inside the learner
expectation. All costs count weight comparisons only.

## One learner against many testers

Fix a prior, a matching rule J(P,Q), and a budget c for mean tester
cost under that prior. There is a learner of mean cost
O_{k,ε}(n + c log₂(2+H)) with expected score ≤ εn against every
such tester. Apply [finite minimax](TREE_PACKING.md#why-tiny-trees-do-not-spoil-the-bound).
A mixture of testers is itself sampleable within the mean budget.
Keep the latent map P ↦ Q alongside each deterministic learner
obtained by fixing coins, so the score is linear in mixtures. There
are finitely many such maps and pruned decision trees. Take the
closed convex hull of the resulting strategies with the cost bound.
The matching rule is fixed throughout this argument. Mixing testers
with their own correlated matching choices would break the proof.

For a genuine posterior version replace B₀ by ⌈log₂ n⌉ for n ≥ 2 and
sort all remaining finite keys of both maps before freezing. Now every
live external arc is certified and the proof works for **every**
consistent Q. Drawing an independent posterior Q given the transcript
and coins gives the same simultaneous score bound at mean cost
O_{k,ε}(n + c log₂(2+log₂ n)). As in the fixed-tree proof include the
mixture index in the transcript. Both versions bound absolute score,
which can be vacuous on very small trees.

[Lean](../../LinearMatroid/AdaptiveTrees.lean) verifies the propagated-key
inequalities, retention arithmetic and score summation, supplementing
the [shared-map lemmas](../../LinearMatroid/SharedReps.lean). The sampling,
minimax and algorithmic bounds are written proofs. The
[stress test](../../scripts/check_shared_reps.py) uses smaller sample sizes and
slower scale growth to exercise missed thresholds and proxy reversals.
