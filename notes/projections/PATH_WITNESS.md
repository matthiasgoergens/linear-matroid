# What an adaptively chosen terminal graph must reveal

A [terminal graph](../graphic/SPLIT_FOREST.md) deletes edges in blocks of
equal label, cheap labels first. It reports x when deletion of x
separates previously connected terminals. After a transcript P of
comparisons, choose such a graph on v vertices with any number of
edges. Require only that its reports are winners on **all extensions
of P**. There need be no promise on other orders. All edge labels
are ground elements.

The [repeated-label forest algorithm](../graphic/LABEL_FILTER.md) finds the
reports in expected O(n+v) further comparisons. How hard is it to
prepare a useful graph in the first place?

**Theorem.** Fix the actual extension. For each integer k ≥ 1, all
but at most v/k distinct reports already have certificates of winning
with at most 2k−2 additional comparisons relative to P. We need not
know the certificates. The statement holds *before* any comparisons
used to run the forest algorithm.

This applies to collections of graphs with v vertices in total, mixing
graphs for wins with reversed dual graphs for losses. Sum the exceptions
over graphs. A positive fraction of reports with linear expected vertex
count implies a positive fraction of labels with bounded actual
certificates in expectation.

## Why a path is a certificate even if there are bypasses

Suppose deleting x splits a particular terminal pair. Let A be the
actual suffix starting at x. Take a path between them using labels
in A, and write W for its distinct labels. Every such path uses x.
Compare x to the other members of W to show they are dearer.

A different completion could leave a bypass. To handle this take H
to be the upward closure of W in P, using the cheaper-first convention.
Then W ⊆ H ⊆ A. Label x is minimal in H because it was first in A.
There is an extension listing the complement of H first, then x and
then the rest of H. In that extension the pair is still joined just
before x, by our path. Immediately afterwards it is disconnected
since H−x ⊆ A−x. The graph reports x, so x raises matroid rank over
the full complement of H.

In **every** completion passing the comparisons, the suffix at x
contains H. The earlier labels are a subset of that complement.
Diminishing returns proves x wins whether or not the graph would
still report it. This step needs matroid structure.

## Finding short paths for almost all reports

For analysis only, take a maximum spanning forest in the actual
order. At every suffix threshold its components are exactly the
components of the graph at that threshold, including after a whole
tie block. Hence we can use the forest to supply paths.

Partition each nontrivial tree into connected edge-disjoint pieces
having at most 2k−1 edges each. All except possibly one have at
least k edges. Root the tree. Each child returns a connected remainder
with fewer than k edges, possibly just its root. Add the joining edge
and combine these branches one by one at the parent. Whenever the
accumulator reaches k, close a piece and reset it. The previous
accumulator had fewer than k and a branch adds at most k. Pass up
the remaining accumulator, closing a nonempty leftover at the root.

Ignore trees with no terminals or no edges. In a tree with t terminals
there are t−1 individual terminal merges when its edges are inserted
dearest first with ties broken. A piece containing u original terminals
has max(0,u−1) local terminal merges. Every such merge is a global
merge on the same edge since the path in the tree is unique. Pieces
use disjoint edges and every terminal occurs at least once. Thus
b pieces account for at least t−b of the t−1 merges.

Each counted local merge joins terminals along a path of at most
2k−1 edges, all at least as dear as the merging label x. Removing
the whole x block separates that pair even in the original graph,
by threshold connectivity and uniqueness of the tree path. The path
argument takes at most 2k−2 comparisons. Every reported label appears
at some merge. There are at most b−1 missing merges, charged to k
edges each, so the total exceptions are at most v/k.

## Even a dense graph needs adaptive preparation

For any fixed R ≥ 1 consider R adaptive batches of arbitrary set
minima and maxima with O(n) expected queries. Only extrema reports
are available. Then choose conditionally sound terminal graphs as
above. To obtain δn distinct reports in expectation on every input,
for fixed δ > 0, the worst-input expected vertex count must be

    Ω(n log⁽ᴿ⁺¹⁾ n)

on binary matroids supplied as two disjoint bases. Here the superscript
counts iterated binary logarithms. This allows arbitrary computation
of the chosen graphs' answers, even a full sort. Graph selection
must precede this computation.

Use the [guarded cube certificate distribution](../adaptive-tests/GUARDED_CUBES.md)
with n = 2^(d+1), initial dimension d₀ = d, and intermediate dimensions
dᵢ₊₁ = floor((log₂ dᵢ)/2) up to D = d_{R−1}. Put

    t = floor((log₂ D)/6),     d_R = t,     ηᵢ = 2^(−2t).

These are valid for sufficiently large d. The coefficient of each
expected batch size in (1) of that proof tends to zero. For the final
batch it is at most 2 t 2^(5t)/D. For every earlier batch it is at
most 2·2^(4t) dᵢ₊₁ / 2^dᵢ₊₁, where dᵢ₊₁ ≥ D. The guard term in (2)
is O(R 2^(−t) n). Thus o(n) labels in expectation are exceptional.

Set k = floor(t/8). The fraction of good-block labels with actual
certificates of length at most 2k−2 is bounded by the probability
that a fair binomial with t trials is at most t/4, which is at most
4/t by Chebyshev. Even counting every exceptional label, the expected
short count is o(n). The theorem gives δn ≤ o(n) + E[v]/k, proving
the claim since t = Θ(log⁽ᴿ⁺¹⁾ n). This leaves unrestricted adaptive
preparations open. In particular a comparison implementation of set
minima could use extra information from its internal comparisons.

[Lean](../../LinearMatroid/PathWitness.lean) checks the suffix argument for
any monotone pair-connectivity predicate given soundness on feasible
suffixes. It also checks the per-tree counting inequality given the
piece bounds. The partition construction, merge accounting and
asymptotic lower bound are written proofs.
