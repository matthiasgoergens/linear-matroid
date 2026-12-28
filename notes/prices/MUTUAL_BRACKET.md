# When both endpoints have to fit

Fix a strict order (break ties by ID), a certified sorted chain and
public bounds L(v) < v < U(v) for each off-chain label, using chain
members and sentinels. Public means determined by the comparisons
already made. We can omit chain vertices. Think of an edge y → x
as an exchange at the minimum basis, y inside, x outside, so y < x.
Call it **mutual** if

    L(x) < y   and   x < U(y).

Thus both actual keys are inside both brackets. Overlap alone
doesn't suffice. Write H for the mutual edges in the graph under
consideration. The point is to make the remaining uncertainty look
like H without finding the basis or learning H.

## One sweep

Use any bipartite graph with fixed sides, and any auxiliary matroid
N on its edges. Scan by increasing L(x), breaking ties by decreasing
U(y), then ID. Start with all vertices live and F empty. Skip edges
touching retired vertices and edges spanned by F in N. Otherwise

1. If y ≤ L(x), record left and retire y.
2. Else if U(y) ≤ x, record right and retire x.
3. Else record pass and add the edge to F.

A retirement gives **one forecast** for its vertex, namely the
successful test against a chain member. At a later edge with
the same y the lower bound can only increase. At a later edge
with the same x the upper bound can only decrease. So a retirement
proves y < x at the current edge and all later incident edges.
None can be mutual. Thus after every prefix F is a basis of the
mutual edges seen so far. Every edge outside the final span of H
is covered by a forecast. This works even without assuming y < x
a priori (then the definition is just the two displayed tests).

The decoder knows the graph, chain bounds and N. It reconstructs
the forecasts from the word alone, since skips depend only on the
past. There are ≤ n retirements and r = rank_N(H) passes. For
r ≤ R, pad the retirement bits, send their count and the lengths
of the at most n+1 runs of passes, padding unused runs with zeros.
Stars and bars gives at most

    (n+1) 2^n binom(R+n+1,n+1)

records. For n ≥ 1 this costs O(n log₂(2+R/n)) bits.

## Two uses of the word

* **Known graph.** Recover F exactly in O(n log₂(2+r/n))
  comparisons without knowing r. The word determines even the
  failed first test at each right retirement and both failures
  at a pass. Hence it specifies a box of slots for the
  [interval simulator](INTERVAL_CLIENT.md). Give each feasible
  word weight two to the negative of its code length, including
  a self-delimiting r and using R = r. The actual word works,
  total weight is at most one and there are at most 2n distinct
  row/answer pairs. In particular the mutual connected components
  of a given graph take linear comparisons, even for dense H.
* **Hidden graph.** Suppose h bits specify the graph and N given
  the public data. Fix R and 0 < η ≤ 1. Spend
  O((h+n log₂(2+R/n))/η) deterministic comparisons on the
  [row lemma](CHAIN_PROBE.md) over all records. For **every**
  such choice with r ≤ R, there exists a set Z of ≤ ηn vertices
  meeting every still uncertified edge outside the span of H.
  Indeed, take the unresolved forecast rows of its actual word.
  The same Z works at every prefix with that prefix's span.
  The comparisons do not require the hidden record. Neither the
  record nor Z is promised as output.

For the free matroid the span is just H. For the graphic matroid
it includes every edge internal to a component of H. The latter
costs O(n/η) for all choices of the basis and any constant number
of vertex masks at once. A mask can be chosen in hindsight.

## A public prediction from hidden components

Suppose removing a vertices from the off-chain exchange graph at
the true optimum leaves mutual components of size ≤ b, b ≥ 1.
Use the graphic construction with a mask removing those vertices.
Count the chain itself as another q removed vertices. Now search
publicly for a basis B and the fewest vertices to remove so that
the **uncertified** exchanges at B have components of size ≤ b.
An exchange y → x is uncertified when y < x has not been proved,
including when the reverse is known. The true basis witnesses a
cost ≤ a+q+ηn by removing the mask, chain and Z.

Make the removed vertices singleton blocks and use the found
components as the other blocks. Every improving exchange across
blocks meets a removed vertex. By [improving cuts](../exchanges/IMPROVING_CUTS.md)
the union of the block solutions misses at most a+q+ηn winners.
Sorting within blocks costs O(n log₂(2b)) comparisons. The search
is free only in the comparison model.

## A restriction on hypothetical hard inputs

On the [record priors](../entropy/PROBE_REPLAY.md#1-count-neighbours-inside-a-private-bracket)
after any expected O(n) preparation, remove any o(n) vertices in
expectation, including the chain. For each fixed d, only o(n)
remaining vertices in expectation can have ≤ d **mutual**
neighbours among the remaining uncertified exchanges at G.

Indeed specify G, the removal mask and all such low-degree losers
by ≤ 3n bits. Keep just edges at those losers. Use the free
matroid with R = dn. After the probes, delete Z as well. All
surviving marked losers now have uncertified degree ≤ d in the
remaining full graph. Except on an event of probability o(1) the
initial mask costs ≤ ηn by Markov. Apply (3) of PROBE_REPLAY with
2η, add back ≤ ηn marked exceptions and take η to zero after n.
Repeat for winners. This upgrades the one-sided bracket lemma,
even when the two one-sided neighbourhoods might appear disjoint.

[MutualBracket.lean](../../LinearMatroid/MutualBracket.lean) proves
forecast propagation and the word existence, budget and coverage
theorem for a general public skip machine. For the matroid instance
use F ⊆ H as invariant, span(H) as tolerated set and r − rank(F)
as budget. This instantiation, the prefix refinement, coding and
applications above are written arguments.
