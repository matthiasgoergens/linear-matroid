# Dense exchange graphs without sorting the cover

[Private fallback assignments](../adaptive-tests/DENSE_ASSIGNMENT.md#an-application-to-comparison-covers)
give a relative result for actual covers even on long staircases.

Consider a public bipartite graph of proposals on n labels. An edge
is active when its column beats its row (strictly cheaper, with public
tie breaking). For example these may be the improving exchanges at
a reference basis. Write k for the minimum active vertex cover size.

A **pattern** consists of t matchings of h edges each, disjoint even
in their vertices, in the public graph. In their given sequence,
**no column of an earlier matching is adjacent to a row of a later
one**. Within a matching there may be arbitrarily many extra edges.
Transposing and reversing the sequence preserves the condition.

**Theorem.** Suppose there is no such pattern, for positive t,h.
For any fixed ε > 0 one can obtain a transcript in expected

    O_ε(n + k log₂(2+t) + min(k,th) log₂(2+th))

comparisons on each input. Let L be the graph of definitely active
edges and U the graph of possibly active edges over completions of
the transcript. On **every** run, simultaneously for **every** cover
D of L, there exists a cover D' of U satisfying

    D ⊆ D',       |D' − D| ≤ ε|D|.                              (1)

No comparisons are needed to recover extensions by enumeration.
Computations on public structures can be exponential. We need no
estimate of k. The pilot is random, and everything after it within
an attempt is deterministic.

In particular, take t = 2. It suffices that there is no empty
h-by-h rectangle of proposals. With h = O(n/log(2+n)) we get
linear comparisons, even for a perfect active matching and even
when sorting the endpoints in [the previous algorithm](THIN_COVER.md)
would cost order n log n. A complete proposal graph works with h = 1.
So does a disjoint union of b complete bipartite graphs with h = 1
and t = b+1, since two groups cannot use the same component.

For a less uniform example, start with a complete graph between
two shores of size m. On the first q rows and columns erase all
but the diagonal. Its induced matching number is at least q, but
h = q+1 works at t = 2. Take q of order m/log m. The guarantee
also permits arbitrary missing entries throughout the matrix as
long as there is no large empty rectangle.

## Guess a scale, then certify it

Take an integer d ≥ max(1,2/ε). Run the [random pivot scan](PIVOT_COVER.md)
to obtain a cover S of the active edges. Write N = |S|. We have
E N ≤ 2k. All possible active edges meet S since replay with the
same coins always gives a cover. One can also check the complement
directly with one batch of set extrema. If N = 0 we are done.

For N < 128dth sort S. Otherwise put

    s = 1 + floor(N/(128dt)).

Partition S by shore. In each shore form ordered buckets of at most
s labels by weight, taking consecutive groups of s except possibly
the last. Keep the last key in each bucket. Use cheapest first for
columns, dearest first for rows. Thus the first bucket is the most
threatening to a target on the opposite shore. Balanced recursive
selection at bucket boundaries costs O(N log(2+dt)) comparisons.
In the sorted case use singleton buckets. No outsider is assigned
to a bucket.

## One forecast per target

Run the [sparse probe lemma](SPARSE_COVER.md#the-probe-lemma) with
a = 128d, using N for its record bit bound. Use every label as a
target once, even those inside S. A record is any mask A ⊆ S.
For each target, forecast the **last key of the first bucket**
containing an unmasked neighbour. This key need not be adjacent.
If no such bucket exists, forecast a blank. The test is positive
if the key beats the target in the threatening direction. Thus
positive tests form an initial segment. The comparison cost is
O_d(n) for all targets and all records together.

Now fix any cover D of L, write c = |D| and follow the record
A = D ∩ S. A confirmed positive forces the target into D since
even the last key beats it and at least one unmasked neighbour
in that bucket therefore beats it in every completion. Thus there
are at most c confirmed positives. Add every unresolved target
to D, at a cost u satisfying

    128d u ≤ 3N + 1 + c.                                       (2)

Consider any still uncovered possible edge, using one of its
endpoints in S as partner and the other endpoint as target. The
forecast for that target must be a confirmed negative. All later
buckets are harmless in every completion. No earlier bucket has
an unmasked neighbour. So the edge uses **the first bucket itself**.
In the singleton case even that edge is impossible.

## Turning a large residual matching into a forbidden pattern

Separate the surviving edges by which shore supplies the partner
in S, assigning edges inside S either way. In either graph, sort
a maximum matching by partner bucket, for the proof alone.

* At most s matching edges use one bucket.
* A partner in a strictly earlier bucket has no public edge to
  a later target. It was unmasked and would have moved that
  target's forecast earlier.

If there were at least t(h+s−1) edges, take h consecutive edges,
skip s−1, and repeat t times. Successive groups have strictly
separated buckets, giving exactly the forbidden pattern (transpose
and reverse if necessary). This argument uses public nonedges,
independently of which possible edges can coexist in a completion.

By the bipartite matching theorem, we can cover the two graphs
with a total of p ≤ 2t(h+s−1) additions. In the bucket case
128dth ≤ N and 128dt(s−1) ≤ N. In the singleton case p = 0.
Together with (2), for e = u+p we have

    8d e ≤ N + c.                                              (3)

## Why the retry test works

Compute the minimum cover size l of L for free. Accept if N ≤ 10l,
otherwise restart with fresh coins. We may forget prior comparisons.
Restoring them only enlarges L and shrinks U.

Whenever N ≤ 4k, apply (3) to a minimum cover of L. Since U
contains the actual active graph, k ≤ l+e. Thus N ≤ 4(l+e)
and 8e ≤ N+l imply N ≤ 10l. This happens with probability at
least half by Markov's inequality. On acceptance, for every D,
N ≤ 10c, so (3) gives d e ≤ 2c, proving (1).

The expected cost of an attempt is as claimed. The bucket case
uses E N ≤ 2k. The full sort charge in the small case uses both
E N ≤ 2k and N < 128dth there. Independent restarts multiply the
bound by at most two, without requiring cost and acceptance to be
independent within an attempt.

## Consequences for the research programme

* After any vertex deletion Z, the maximum matching sizes of
  U−Z and L−Z differ by at most ε(|Z| + ν(L−Z)). Add Z to a
  minimum cover of L−Z, apply (1), and remove Z again.
* The [exchange rank objective](SPARSE_COVER.md#application-to-exchange-graphs)
  loses at most ε|D| even relative to an optimistic solution
  covering only L. For added rows contract them. For added
  outsiders retain them. Neither operation increases the rank
  charge on previously contracted outsiders.
* We can combine this with [thinning](THIN_COVER.md) on a separate
  public set of proposals. Each part protects every actual cover,
  so take the union of the additions, splitting the error budget.
  For example the dense part may have no large empty rectangle
  while the other part has arbitrary proposals but only O(n) hits
  away from O(n/log n) exceptional vertices.

The hypothesis concerns one reference graph. It does not ensure
a positive rank margin. Conversely even a staircase of nested
neighbourhoods admits large patterns by grouping its diagonal
into consecutive intervals. Such a graph needs a different argument
for linear cost. In particular this does not settle arbitrary
matroid optimisation.

## Checks

[Lean](../../LinearMatroid/OrderedBlocks.lean) checks the earlier
bucket exclusion, pattern extraction from an indexed matching,
the loss calculation and acceptance inequalities.
[The probe proof](../../LinearMatroid/SparseCover.lean) checks the
accounting behind (2). The graph construction, matching duality
and expectation arguments here are written proofs.
[The block audit](../../scripts/check_ordered_blocks.py) directly
tests the first-bucket rule in both orientations on small graphs.
[The probe audit](../../scripts/check_sparse_cover.py) separately
tests the weighted scan.
