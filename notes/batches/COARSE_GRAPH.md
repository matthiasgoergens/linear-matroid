# Find almost exactly the wrong guesses in linear comparisons

Give a simple graph on n keys with one guessed direction per edge.
A hit is an incorrect guess. On every strict order, with w actual
hits, we can return a set containing **all** hits with

    expected extra edges ≤ ε(n+w),
    expected comparisons O(n/ε)

for any 0 < ε ≤ 1. No estimate of w is needed. Off-graph comparisons
are allowed and all structural work is free. In particular we can
reduce an arbitrary graph to expected size O(n+w) with linear
comparisons, certifying every omitted direction. Learning the exact
hit set can require sorting. This strengthens [edge screening](EDGE_SCREEN.md)
for simple graphs.

Here is the key observation from [pooled thresholds](../certificates/THRESHOLD_POOL.md).
If many requests have cutoffs taken from the same small set, we can
afford to learn long sorted lists of these cutoffs. We first replace
every cutoff by a slightly more permissive one from a small set.
We then turn the graph around and exploit the common set.

## Fixed scale

Orient the requests so that edge xy is a hit if x < y. Regard x
as a column and y as a row. Each side uses at most n keys.
Fix an integer K ≥ 1. We prove the bounds

    E comparisons = O(n+w/K),    E extra edges ≤ 3nK.

Put ℓ = ⌈log₂(K+1)⌉ and q = ⌈K/ℓ⌉. Then K ≤ qℓ ≤ 2K.
A useful cost rule is that for n requests on a common universe
of u threshold keys we can learn the first O(Kℓ) distinct eligible
keys per request **in order** for expected

    O(u log₂(2+n(Kℓ)²/u))

comparisons by [batched bases](BATCH_BASES.md) on uniform matroids.
This is O(n+w/K) in expectation whenever E u = O((n+w/K)/ℓ).
Use concavity, monotonicity, and log₂(2+K²ℓ³) = O(ℓ).
In particular repeated threshold values in one list are harmless.
Recover their occurrences in public tie order from the sorted
distinct values. The empty universe costs nothing.

## Round the row cutoffs upwards

Sample columns independently with probability 1/ℓ, once for the
whole graph. Learn the first qℓ sampled neighbours of every row
in increasing order by the cost rule. At each row y probe positions
q, 2q, …, qℓ until the first neighbour no cheaper than y. Use that
neighbour as threshold tᵧ. If a requested position does not exist,
use infinity. If **all** ℓ probes succeed in finding cheaper keys,
use y itself. Call this last case heavy.

The relaxed test x < tᵧ preserves every hit. Across rows each
successful probe spends q sampled hits, so the expected number of
probes is at most n + w/(qℓ). The expected number of heavy rows
is at most w/(qℓ²) ≤ w/(Kℓ). Thus finite thresholds use only the
sample and a few extra keys, as needed for the cost rule.

In each row the relaxed test adds at most the number of nonhits
visited up to the qth sampled nonhit, truncated at exhaustion.
Indeed, after skipping complete chunks of sampled hits at most q
more sampled neighbours are needed. This argument also covers the
infinite threshold. On the fixed nonhit list the coins are fresh
independent Bernoulli trials, regardless of the hit coins of this
row. The expected number visited is at most qℓ. Simplicity of the
graph matters here. A repeated neighbour would reuse a coin.
Consequently the relaxed hit count W satisfies E W ≤ w + 2nK.

## Read the cutoffs from the other end

Include all infinite-threshold incidences directly. At each column
x learn the first Kℓ remaining incident threshold occurrences in
**decreasing** order, using the cost rule with fresh randomness.
Test positions K, 2K, …, Kℓ against x.

* When a position fails x < tᵧ, keep the prefix through that position.
  If the list ends before a requested position, keep the entire list.
  This adds at most K nonhits of the relaxed test per column.
* If all ℓ positions pass, mark the column for exact processing.
  It has at least Kℓ relaxed hits.

These probes cost at most n + W/K comparisons. On marked columns
run [graph correction](BUCKET_GRAPH.md) on the remaining finite
threshold tests, guessing no relaxed hits. Retain precisely the
relaxed hits there. The vertices needed are the marked columns and
the finite thresholds. Their total expected count is O((n+w/K)/ℓ)
by the threshold bound and the charge W/(Kℓ). Equality of IDs is
free. Repeated tests can be coalesced.

With v vertices the conditional correction cost is at most
O(v log₂(2+W/v)). Its expectation is O(n+w/K) by joint concavity
of this perspective and E W ≤ 2K(n+w/K). This proves the fixed
scale result, including both sources of extra edges.

## Pick the scale without knowing w

For n positive sample n ordered pairs with replacement from the
n² possible pairs, counting hits only in their public column-row
orientation. Let X be the number of hits, binomial with mean w/n.
Take K = ⌊ε(X+1)/3⌋. At K = 0 use exact graph correction, which
costs O(n+w) and adds no edges. The expected extras are at most
3n E K ≤ ε(n+w). With fresh coins the conditional comparison cost
is O(n+w/(K+1)) in both cases. For w > 0 use

    E[1/(X+1)] = (1−(1−p)^(n+1))/((n+1)p) ≤ n/w,   p = w/n².

This follows by expanding the binomial and shifting the index.
Since K+1 ≥ ε(X+1)/3, this proves the comparison bound. At w = 0
it holds directly. The empty graph needs no work.

## Scope and checks

For a matroid reference basis apply this to improving exchanges.
We now have a public supergraph of expected size O(n+w), without
learning which exchanges actually improve. The containment is
one-sided. A method requiring known active paths cannot treat the
extra edges as active. A method needing only upper bounds on
eligibility can use the whole graph.

[Lean](../../LinearMatroid/CoarseGraph.lean) checks the block-end
probe inequalities and the truncated waiting-time bound by summing
over all coin tapes. The algorithm and overall cost are written
proofs. The [regression](../../scripts/check_coarse_graph.py) checks
containment and the weighted estimates over all common samples on
four columns for two eligibility patterns and three scales.
