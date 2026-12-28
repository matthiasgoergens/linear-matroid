# Recover a narrow graph despite hidden exceptions

[Refreshing the screen](REFRESH_SCREEN.md) gives n L^(1/2+o(1))
expected comparisons under inverse logarithmic switch decay at
one scale. Only the original pointers need to survive into minors.

Suppose we have unsorted brackets around the weights. A few brackets
can be arbitrarily wide. How can we prevent those few labels from
linking distant parts of the order? Build a **supergraph** before
trying to identify a small deletion set. A sparse subgraph could lose
its short paths precisely when we remove the offending labels.

Here is a consequence for any matroid after one comparison transcript.
Write H = 1 + log* n, L = ceil(H log₂²(2H)), and take t = 2^L.
In the true order partition the labels into intervals of length at
most t. Write δ = Σ_W σ(W)/n for the sum of the largest
[simultaneous switches](../lower-bounds/SWING.md) in the intervals, normalised by n.
Use the original problem throughout this test.

* If δ = o(1), exact optimisation costs **o(n L)** expected additional
  comparisons. A single scale suffices, with no assumption on minors.
* If δ = O(1/L), the bound is **O(n (L log₂(2L))^(2/3))**.
  This includes inverse logarithmic decay at the specified scale.

Only comparisons are charged. The algorithm can search exponentially
many layouts for free. The partition, δ and hidden exceptions need
never be supplied. This does not prove that cheap transcripts with
small δ always exist.

## Screening lemma

Use distinct integral positions in the original order, possibly with
two extra sentinels. For each remaining label x we know keys

    a(x) ≤ x ≤ u(x).

Let m count distinct endpoint keys. Call x wide if u(x)−a(x) > w in
positions. Write q for the unknown number of wide labels. We can
predict a basis missing at most q true winners in expected

    O(n L(w) + m L + m log₂(2 + n(w+2)/m))

comparisons, with L(w) defined as for n and w ≥ 1. Empty instances
are free. Endpoints need not belong to the remaining minor.

Compute a reference basis B using lower keys with public ties,
splitting equal keys into groups of size L for the
[repeated-key algorithm](../adaptive-tests/BLOCK_PILOT.md#4-exact-solution-with-polynomially-many-copies-in-h).
This costs O(n + m L) in expectation. For every public exchange b → x
at B, with b inside and x outside, we have a(b) ≤ a(x). In particular
an improving exchange satisfies

    a(b) ≤ a(x) ≤ x < b ≤ u(b).

For each distinct lower key A of basis rows form the set of **distinct**
lower keys a(x) reached by any public exchange from any row with
a(b) = A. Obtain its first w+2 keys in increasing order, or all if
shorter. Use [ordered jumps](SPAN_BATCH.md#a-tool-for-small-budgets)
of the cardinality on that set capped at w+2, scanning cheap first.
There are at most m lists on m keys, so this costs O(m log₂(2+w))
in expectation. For each row b compare u(b) against its list.
[Graph comparisons](BUCKET_GRAPH.md) on the endpoint keys cost
O(m log₂(2+n(w+2)/m)) in expectation for all these tests together.

Flag b if the (w+2)nd key exists and is at most u(b). The keys are
distinct and start at or after a(b), so every flagged row is wide.
For each unflagged row keep all public exchanges whose target lower
key is among the first w+1 and at most u(b). This keeps **every**
improvement on that row. It also keeps false positives. Between
two narrow labels every kept edge satisfies

    b ≤ x+w,       x ≤ b+2w

in true positions, using b ≤ a(b)+w and x ≤ a(x)+w ≤ u(b)+w.

Find a smallest set D containing the flags such that the kept graph
outside D admits a numbering satisfying those two inequalities.
The wide labels are feasible by compressing the true order, so
|D| ≤ q. **Any** feasible numbering works for all actual improvements
outside D. No test of whether the removed labels really are wide is
necessary.

Force B on D by contracting its members there and deleting the
others. Exchanges at the remaining reference basis are induced.
Apply the [bandwidth algorithm](BANDWIDTH.md) at width 2w in the
minor and lift. Releasing one forced label changes the lifted optimum
by at most one exchange by greedy deletion or its dual. Thus we miss
at most |D| winners. This is a feasible basis prediction.

## Choose the sample density

Take integers 2 ≤ k ≤ L and d ≥ k. Use the [packet threshold
algorithm](../packets/PACKET_THRESHOLD.md) at density 1/d. We allow d < L here.
The sampled packet solve costs O(n + nL/d) in expectation by the same
grouping argument. All other packet costs remain O(n), since the
truncation and overflow estimates there hold for every d ≥ 1.

Fix certified decisions, use sampled labels as their own anchors,
and fill missing bounds with sentinels. Use the
[two-sided rounding](BANDWIDTH.md#two-pointers-to-one-allowing-hidden-exceptions)
with k chunks per endpoint list. The resulting brackets have

    E m = O(kn/d),    E q = O(n/k + n/d + dnδ),    w = 2t,

for d ≤ n. Indeed either original endpoint within t suffices except
for the rounding losses. Narrowness is measured before compressing
the order. Rounding costs O(n log₂(2k)). By concavity the graph bill
is O((kn/d) log₂(2+d(w+2)/k)) in expectation.

Take d = ceil(k²/log₂(2k)). For k³δ ≤ C log₂(2k) with fixed C,
we have E q = O(n/k). Repair the prediction by
[sample potential](../repair/SAMPLE_POTENTIAL.md). Its symmetric difference
is at most 2q. Concavity of z log₂(2n/z) on [0,n] and the linear
term give expected repair cost O(n + n L log₂(2k)/k).
Since log₂ w = L+1, the total is

    O(n (L(w) + L log₂(2k)/k)).

Here L(w) = O(L(L)) = o(L). Small n with d > n may be handled by
sorting as L² ≤ n eventually. If δ tends to zero we may let k grow
without bound up to L subject to the condition. If δ = O(1/L) use
k of order (L log₂(2L))^(1/3). For unknown δ try powers of two k
from the largest down to two with a sufficiently large constant
multiple of the displayed budget, restarting with fresh coins on
timeout. The variable terms grow geometrically over pairs of trials,
and L(w) = O(log₂(2L)) is absorbed even at k near L. At and below
the first adequate k, success probability is at least 3/4 by Markov
(use C = 8 and adjust k by a constant factor). Repeat at two as
needed. All completed answers are exact.

## Checks

[IntervalScreen.lean](../../LinearMatroid/IntervalScreen.lean) proves
coverage, feasibility and transfer from the ordered prefix interface,
assuming the cutoff spacing and prefix completeness. The algorithms
producing that interface, the comparison bounds and repair argument
are written proofs. [The finite test](../../scripts/check_interval_screen.py)
constructs the lists directly on binary instances and tries every
minimum feasible deletion, checking the induced edges and lifted
prediction. It does not measure comparison complexity.
