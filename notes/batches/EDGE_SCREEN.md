# Keep a sparse superset of the wrong comparisons

[Coarse graph correction](COARSE_GRAPH.md) now reaches expected size O(n+w) in expected linear comparisons on simple graphs. The code below also handles parallel occurrences.

Suppose we expect about n log B wrong guesses on a graph of
comparisons. Learning their identities can cost n log log B.
But **a superset of size O(nB) costs expected linear comparisons**.
We can allow any fixed power of log B in the hypothesis. We can
also hide arbitrary errors at a few unknown vertices.

The point is to prepare [cached union pilots](../certificates/CACHE_UNION.md)
without learning the entire improving graph. In that application
it is fine to include extra edges. They were eligible all along.

## Statement

Give a graph on n keys with one guessed direction per edge. Use
a strict order and call a wrong guess a hit. Write w for the number
of hits. Fix integers a ≥ 2 and T ≥ 1. Put B = 2^a and L = a^T.
There is an explicit randomised algorithm returning a subgraph
containing **every** hit, on every run. On every order,

    E comparisons ≤ O_T(n + w/L),
    E edges kept ≤ O_T(B(nL + w)).

There is no promise on w and no prior. In particular for any
B₀ ≥ 2 and fixed T, taking a about half of log₂ B₀ gives expected
O_T(n) comparisons and O_T(n B₀) retained edges when
w = O(n log₂^T(2B₀)). Rounding a up to at least two only changes
constants. Disjoint cliques of order L show why actually resolving
all the directions can be more expensive, even with w ≤ nL.

## One pass

There are M > 0 edges. Take an integer scale λ ≥ 1. We will set
aside likely hits, leaving the rest for the next pass. The bounds are

    E comparisons          O(n + w/λ),
    E false inclusions     O(B(nλ + w)),
    E hits left over       O((nλ + w)/a).

A false inclusion is a correct guess kept in the output. Leftover
hits still have to be recovered. An empty graph needs no work.

**A code for a small experiment.** Fix any ordered sample of k
different edges. Each possible orientation with u hits gets mass
2^(−2n−2u). Total mass is at most one. Indeed encode at each key
the numbers of incoming and outgoing hits in the guessed graph,
in unary with terminators. The counts determine actual indegrees.
Two different acyclic orientations cannot have identical indegrees,
since their differences would form a nonempty balanced directed
graph in the first orientation. Equivalently use the
[graph code](BATCH_SELECTION.md#a-graph-with-few-surprises).

Given the actual bits of a prefix, restrict the masses to consistent
orientations. Forecast a hit at the next position if at least 1/B
of the remaining mass has a hit there. All of this uses unweighted
enumeration. If we really read all k bits in order, with r missed
hits and f false inclusions, the initial to final mass ratio gives

    B^r ≤ 2^(2n+2u),       (B/(B−1))^f ≤ 2^(2n+2u).

Thus r ≤ 2(n+u)/a and f ≤ 2B(n+u), using (B/(B−1))^B ≥ 2.
[Lean](../../LinearMatroid/EdgeScreen.lean) proves the two ratio
inequalities for the sequential forecast after clearing denominators.

**Forecast all unobserved edges at one position.** Permute all M
edges uniformly, set k = ⌈M/λ⌉, and independently choose j uniformly
from 0 through k−1. Learn only the first j directions by
[graph correction](BUCKET_GRAPH.md). Keep their hits and discard
their nonhits. The expected number of hits examined is at most
kw/M ≤ w/λ + 1. The correction cost is linear in n plus that count
in expectation.

For each remaining edge separately, swap it into position j+1,
use the first k edges of this modified permutation as the ordered
sample, and forecast the next bit from the same known j bits.
Undo the swap. Set aside every predicted hit. The other unobserved
edges go to the next pass. No direction of the suffix is needed.
In particular we use the code on the **modified** sample, even for
edges that originally lay outside the first k.

For fixed j and suffix position i the swap is a bijection on
permutations. Each type of mistake therefore has expected count
(M−j) times its probability at step j+1 of the sequential experiment.
Average in j. The result is at most M/k times the expected number
of mistakes of that type in the k-step experiment. Now M/k ≤ λ
and E u = kw/M. Substituting proves all three bounds. There is no
independence assumption on the simultaneous forecasts.

A [regression](../../scripts/check_edge_screen.py) checks both
path inequalities and the exact two mistake identities on a cyclic
proposal on K₄, for every order, sample size and permutation.

## Iterate, then verify

Run T passes at scales a^T, a^(T−1), …, a. Keep the same B.
Given the past, the one-pass estimates apply with fresh randomness.
If the current scale is λ and the current hit count W, the next
expected count divided by λ/a is O(n + E W/λ). Thus at every
step E W/λ = O_T(n + w/L), and after the last step we have
O_T(n + w/L) expected residual hits. Learn every residual direction
by one final graph correction and add its hits. This guarantees
containment even if every forecast was wrong. Summing costs and
inclusions proves the theorem. The sampling and iteration arguments
are written proofs.

## Permit a hidden set of bad vertices

Suppose k unknown vertices meet all but w hits. Choose any integer
price P ≥ 1. We can first delete a returned vertex set Z, then
retain all hits outside Z in a graph C, with

    E |Z| ≤ O(k + w/(PL)),
    E |C| ≤ O_T(B(nL + PLk + w)),
    E comparisons ≤ O_T(n + Pk + w/L).

Sample edges independently at rate 1/Q with Q = PL. Run the
[random pivot cover](../certificates/PIVOT_COVER.md) on sampled
hits. Its victims Z have expected size at most 2(k+w/Q), since
the hidden vertices plus one endpoint of each sampled exceptional
edge cover the sample. No witness is needed.

Here is a useful thinning identity for that scan. Freeze the
random vertex order. For a fixed hit xy with x earlier than y,
hold every other edge coin fixed. With its coin off, both endpoints
survive exactly when, with the coin on, x is the **only** earlier
kept neighbour of y. Indeed decisions before y are identical and
y stays precisely when no earlier kept neighbour blocks it. Thus

    E hits outside Z = (Q−1) E victims with exactly one earlier kept neighbour
                     ≤ (Q−1) E |Z|.

Each such victim contributes once. This also holds for Q = 1.
The scan need not report these neighbours. Apply the preceding
theorem on the remaining graph. This gives the displayed bounds.
Compare the related [matching pilot](../certificates/THIN_COVER.md),
which charges free edges and also sorts its endpoints.

## Application to arbitrary matroids with a reference

Use the [cached union](../certificates/CACHE_UNION.md) setting
with n keys and at most n unit requests. Each row has a supplied
cutoff key. Delete h unknown keys for analysis. Outside e exceptional
rows assume the following.

* Each nonempty clean row has its minimum at or before the cutoff.
* Each clean minimum occurs at most a constant number of times.
* In total O(n log₂^T(2P)) clean incidences lie at or before the
  cutoffs, where P is the usual repair price and T is fixed.

Then **O(n + P(h+e)) expected comparisons** suffice to predict
the clean minima with O(n/P + h + e) expected row errors. The
previous [cutoff argument](../certificates/CACHE_UNION.md#finding-a-small-incidence-set-by-comparisons)
used O(n) clean incidences. Here even the exceptional rows may
have arbitrary degree.

Use separate row and key vertices, with row weights given by
cutoffs. Resolve ties of copies so equality counts as a hit.
These comparisons can all be simulated from the original keys.
The hidden vertices are the h keys and e rows. Use a equal to
max(2,⌊(log₂ P)/4⌋). Thus B L log₂(2P) = O_T(√P).
Delete Z and retain C, including false positives. A deleted row
costs one error, and a deleted key destroys at most a constant
number of nonexceptional clean minima. Every other clean answer
persists, since we kept all hits and added no ineligible key.

Conditionally on C, the plain incidence construction with blocks
of size ⌊√P⌋ costs an extra O(|C| log₂(2P)/√P) beyond linear
initialisation and the repair charges. This follows by scanning
the full blocks and high-degree core each round. Its expectation
is O_T(n + P(h+e)), as required. Charge newly damaged rows as
exceptions and use fresh coins in collision sampling.

For fundamental cocircuits take the basis members as cutoffs.
If the deleted keys avoid the reference and clean minima are
distinct outside the exceptional rows, union the predictions and
[repair](../certificates/DOUBLE_SAMPLE.md#application-to-arbitrary-matroids)
for an exact optimum at the same expected cost. We still need a
suitable reference. Nothing in the graph theorem assumes one.

[Protected prefixes](SAFE_PREFIXES.md) compute automatic cutoffs by batched selection on a common key sample, including for matroid rows.
