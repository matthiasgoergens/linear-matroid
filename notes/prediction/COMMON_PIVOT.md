# Common extrema by matching, and why the flats must adapt

There are two separate choices in [flat voting](FLAT_VOTES.md).
Which flats shall we use? Given their lists of anchors, which keys
should we delete to make the two extrema agree?

* For **two-sided equality**, the second question has a linear
  comparison approximation with constant loss per hidden deletion.
  No sampling of requests or sorting of auxiliary bases is needed.
* For the first question even a uniform matroid can require an
  exponential menu of flat pairs for linear net votes. One median
  followed by choosing flats adaptively gives half the rank in votes.

All guarantees count comparisons on strict orders. Structural searches
may take exponential time.

## 1. What one public assignment buys

Use m requests on m keys. At i ask for the maximum of X_i and the
minimum of Z_i. As in [blocker sampling](BLOCKER_SAMPLE.md), a packing
uses each request and each answer at most once. It may have any
additional public hereditary constraint. Fix a benchmark deleting
A from all X lists and K from all Z lists, with d = |A|+|K|.
Suppose it packs h equal answers. Put t = m−h.

Ignore weights. Choose a largest legal packing assigning each chosen
request i some pivot p_i in X_i ∩ Z_i. Write p for its size, so p ≥ h.
This assignment is public. Use a bipartite graph with a vertex per
assigned request on the left and two copies of the keys on the right.
The hidden violations at i are

    x in X_i with x > p_i,       z in Z_i with z < p_i.

A cover discards requests on the left and deletes keys globally on the
indicated side on the right. Every retained pivot separates the lists
in the weak sense max X ≤ pivot ≤ min Z, with vacuous bounds allowed.

**Counting lemma.** Deleting A,K leaves violations at at most t+d
assigned requests. Indeed at most t are outside the benchmark.
At every other request all surviving X entries are at most all
surviving Z entries. If the pivot survives on both sides it must be
the common answer. Every failure therefore consumes a deleted pivot.
They are distinct. The same argument works if the benchmark only
separates the lists at h requests, even without specifying answers.

Charge one per discarded request and w per deleted endpoint, w = 1 or 2.
The optimum cover costs at most t+(w+1)d. Find a cover of expected
cost at most 1+ε times optimum by [pivot descent](../certificates/PIVOT_DESCENT.md)
in expected O_ε(m) comparisons. For w = 2 duplicate each endpoint,
giving the copies identical neighbourhoods. A partial group of copies
in a cover can be dropped. Copies of one key use public tie breaks,
and comparisons against the pivot itself are omitted.

Two consequences, with independent choices of w:

* **Literal equal answers.** Take w = 2. Discard also any surviving
  request whose pivot was deleted on either side. This costs at most
  one more request per deleted endpoint. The remaining packing is
  valid by heredity. Expected size minus deletion count is at least

      p − (1+ε)(t+3d).

* **Duel votes.** Take w = 1. Use X_i for the anchors outside the
  reverse flat and Z_i for those outside the forward flat. Include
  simultaneous outsider feasibility in the public packing constraint.
  A pivot may itself have been deleted. We still know its identity
  and can compare it with the outsider. The two predecessor bounds in
  [the Lean vote lemma](../../LinearMatroid/FlatVotes.lean) only need
  separation. Restoring the deleted anchors costs at most d' wins
  across the two scans for d' actual deletions. Hence the expected
  certified sum of error bounds is at least

      p − (1+ε)(t+2d).

  This also works against any benchmark separating h requests,
  though p ≥ h requires a public packing of that size. A linear margin
  over 2k suffices for a Las Vegas duel by retrying with fresh coins.

Every returned certificate is valid. The expectations concern its size
and the comparison cost. For example h ≥ 0.9m and d ≤ 0.05m give at
least 0.68m expected net votes for ε = 0.1. The [earlier sampling
bound](BLOCKER_SAMPLE.md) charged a logarithmic factor on d.
For one-sided answers there need be no intersection to work with.
The earlier [transversal nomination](../certificates/TRANSVERSAL_NOMINATION.md)
already avoids sorting in that setting. With sample rate a it loses
at most am + d/a distinct answers in expectation before charging
deletions. Its low-rank solve is linear by [rank repair](../repair/ROOT_REPAIR.md)
when a = O(1/(L log(2L))) in that note's notation.

## 2. No small fixed library of flat pairs suffices

Consider the uniform matroid of rank m on two disjoint bases Y,X,
all Y visible. Both local matroids are uniform of rank m. Fix N ≥ 1
pairs of flats before seeing the order. Even after learning **all**
weights, choose any j distinct outsiders, a pair from this library
per outsider and arbitrary thresholds. Each flat must omit its own
outsider and contain the other j−1. Allow global deletions on the two
anchor sides costing d in total. Require only the weak predecessor
bounds of the vote lemma, so this includes thresholds that are not
common extrema. The score of this certificate is j−d.

**Theorem.** On a uniform random anchor order, with probability at
least 1−δ every such certificate has

    j−d ≤ 1 + 2 ceil(√((m/2) ln(2N(m+1)/δ))).

For each pair let X_i,Z_i be the reverse and forward outside-anchor
lists. For every prefix length r, count X_i in the suffix after r and
Z_i in the first r. With the stated probability each count is at least
its mean minus the displayed square-root ceiling u. This is the
one-sided Hoeffding bound for sampling without replacement, applied
to the first r or last m−r positions and union bounded over all lists
and cuts. Empty segments need no estimate.

Take any selected pair, assuming j > 0. Each proper flat has at most
m−1 entries including the other j−1 outsiders. Thus each outside list
has size at least j. Cut after the last anchor no dearer than the
threshold. All X_i anchors in the suffix and all strictly cheaper
Z_i anchors must be deleted. At most one prefix anchor ties the
threshold. Consequently

    d + 1 ≥ (m−r)|X_i|/m + r|Z_i|/m − 2u ≥ j − 2u.

This proof needs only one pair of the certificate, even if it and the
other pairs are chosen after sorting. More generally if every proper
flat in both local matroids on Y ∪ X has size at most m−1+ℓ, add ℓ
to the bound. The restriction is on a single simultaneous batch with
the stated deletion accounting.

Thus exp(o(m)) pairs give o(m) net votes on some order. Randomly
preparing such a library independently of weights also fails in
worst-input expectation by averaging, taking δ = 1/m for m ≥ 2.
Even a binary preparation tree of depth o(m) outputting a polynomial
library per leaf fails, by taking the union over its leaves.

**After selection.** Take j = floor(m/2) arbitrary outsiders and
separate the cheapest j anchors from the rest by linear selection.
For each outsider put all its fellow probes in both flats. Add the
cheap anchors to its forward flat and the dear anchors to its reverse
flat. Both sizes are at most m−1. Compare with the last cheap anchor
for m ≥ 2. The predecessor conditions hold without deletions. This is
the uniform case of the [directed cut test](DUEL_CUT.md). It shows why
linear comparisons spent learning which flats to use can be essential.
There is no superlinear lower bound here for ordinary optimisation.

## Checks

[Lean](../../LinearMatroid/CommonPivot.lean) proves the pivot charge,
the converse separation test, the distinct charge count for lists
and the scaled discrepancy inequality. The cover algorithm, probability
tail and assembly above are written arguments. The [checker](../../scripts/check_common_pivot.py)
enumerates every two-key set system and samples five-key systems.
It checks every deletion pair and computes the exact weighted cover
costs by enumeration, without testing the randomised cover routine.
