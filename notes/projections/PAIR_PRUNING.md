# Localise hidden pivotal pairs by pruning open wedges

[Two releases](PAIR_ATOMS.md) remove both logarithmic costs with a stronger bound on the number of unpaired labels.

A candidate graph can be reduced to small components without comparing
its edges. Each round solves many projections at once. Its cost depends
on the number of **true** pairs absent from the current graph, even
if there are millions of false edges.

Use the [colour release model](COLOUR_PAIRS.md) on any n-label matroid.
The strict cheap-first order has a designated collection of disjoint
consecutive pairs whose swaps change greedy, leaving h unmatched labels.
The algorithm receives neither the matching nor h. Charge only comparisons
and allow free unweighted search. Write

    H = 1 + log* n,    F = H ⌈log₂(2H)⌉².

**Theorem (written proof).** For any integer k ≥ 2, with L = ⌈log₂(2k)⌉,
exact optimisation takes expected

    O(n L + F (n/k + h k³ L²))                                      (1)

comparisons on each input. In particular taking k = max(2,H ⌈log₂(2H)⌉)
gives expected **O(n log₂(2H))** comparisons when

    h ≤ n ⌈log₂(2F)⌉² / F⁴.

This is a slower growing rate than the square root in the colour
algorithm, with a more restrictive exception budget. Compared with
the [sorted sample](../prediction/FLAG_SAMPLE.md) it allows many more
exceptions but does not achieve linearity. All the factors involving
H count asymptotically, however small they may be in practice.

## The observation used in every round

For a release S put one copy of every label outside S first, both
copies of S next in true order and the remaining copies last, as in
[colour releases](COLOUR_PAIRS.md#what-a-single-release-sees).
The middle stage is a matroid on copies of S with public internal
tie breaks. Compute the greedy counts. The tight sets of the resulting
doubled base partition the labels into atoms. Three facts from that
argument apply to **every** S.

1. No two released labels have the same atom.
2. Among true pairs with exactly one released endpoint, at most 2h
   have different atoms. This bound is independent of how many pairs
   were released together.
3. The total absolute error of forecasting one per released label
   is at most h + 2t(S), with t(S) the number of fully released pairs.

For a family of q releases fixed before the batch starts, use
[sparse count repair](../repair/PRICE_ROUNDS.md) **once** on the
direct sum of all middle stages. The same label always uses the
same key. Forecast its total by its number of releases. The sum of
absolute aggregate errors is at most the sum of the individual
bounds. The expected cost is therefore

    O(n + F (q h + 2 Σ_S t(S))).                                    (2)

The count solver recovers the individual bases, not just their totals.
Indeed even knowing the exact totals suffices by unweighted search.
Any tuple of bases with those totals has optimal aggregate cost under
distinct key ranks, hence is optimal in each summand. This fixes
each summand's counts by the strict key order and the greedy prefix
rank equalities. One may choose public clone ties afterwards.

## One round

Let G have degree at most k−1 on the still active labels. We would
like a subgraph J in which every path of length two has endpoints
equal or adjacent in G. Call x,y,z an open wedge if xy,yz are edges
in G and x,z are distinct non-neighbours in G.

Make q = ⌈512 k² L⌉ independent probes. For each, mark vertices
independently with probability 1/(4k), and release just the marked
vertices having no marked neighbour. These sets are independent in G.
If both ends of some open wedge were never released together, isolate
its middle vertex (remove all its edges). Apply this to all such wedges.
Using the batch results, remove any edge whose endpoints are in different
atoms in a probe releasing one endpoint.

Then **J² ⊆ G**, including diagonals. Indeed if the two edges of an
open wedge survived, there was a probe releasing both ends. Each end
would share its atom with the middle and hence with the other end,
violating fact 1.

For a fixed open wedge the probability of releasing both ends is at
least 1/(32k²). Given both marks, at most 2k neighbours can prevent
the release, with conditional probability at most 1/2 by a union bound.
The miss probability after q probes is at most exp(−16L) ≤ k⁻¹⁶.
There are at most nk² wedges. Thus the expected number of true edges
lost by isolation is at most n/k¹⁴. The atom tests remove at most
2qh additional true edges by fact 2. The estimates hold conditionally
on all earlier observations.

Let b count the true pairs with both endpoints active but their edge
absent from G. A true edge in G never contributes to t(S). For an
absent pair to contribute, both endpoints must be marked. Thus

    E Σ_S t(S) ≤ q b/(16k²).

This distinction between the costs of facts 2 and 3 prevents the error
bound from multiplying by the number of probes at every round.

## From local tests to components

Use [random colours](COLOUR_PAIRS.md#short-lists-and-paths) with k
colours just up to the mutual nomination graph G₀. Keep the retired
guesses. The expected cost is O(n + F(n/k + k h)). All but O(k h)
labels are either correctly retired or covered by true edges of G₀.
This last assertion holds on every run.

Take t = ⌈log₂ k⌉ pruning rounds. A path of length at most 2ᵗ in
Gₜ has endpoints equal or adjacent in G₀. Pair successive steps
and shortcut them in the previous graph, padding with diagonal
steps if necessary. Iterate. In particular a simple path of length
k cannot exist, as its first k+1 vertices would all lie in the
closed G₀ neighbourhood of its start, of size at most k. Thus
**every final component has size at most k**, even if a probe missed
a wedge.

Sort each component separately in O(n L) comparisons. Predict
alternating membership there, starting with a winner. If the component
is fully covered by retained true pairs this is exact. Those endpoints
were consecutive in the full order and are still consecutive inside.
Otherwise charge up to k errors to an uncovered label. Retired errors
remain charged separately.

## Total cost

At any round and at the end the expected number of uncovered active
labels plus incorrect retirements is at most

    B = O(k h + L (q h + n/k¹⁴)) = O(h k² L² + n L/k¹⁴).

In particular E b ≤ B. Formula (2) over all rounds charges

    O(n L + F L (q h + L B)) = O(n L + F(h k² L⁴ + n/k)).

The expected number of membership errors is O(k B). Apply sparse
count repair one last time, with individual keys. This costs expected

    O(n + F (h k³ L² + n/k)).

Since L² = O(k), adding the initial release, rounds, sorting and
repair gives (1). For the stated choice k = Θ(F/log₂(2F)), we have
L = Θ(log₂(2F)), so each error term with its factor F is O(n L)
under the stated exception bound.

[Lean](../../LinearMatroid/PairPruning.lean) verifies the square
inclusion from the probe tests, path shortcutting and containment of
every simple path in its starting neighbourhood. The probability
bounds and composition with the projection and repair solvers are
written proofs.

## What the reduction leaves

There are now two sources of the logarithm. We pay once per adaptive
pruning round, and then once per level of sorting inside the small
components. For an arbitrary matching known only to consist of
consecutive pairs, alternating membership in sorted order can encode
the odd-rank problem. Removing the sorting step may require exploiting
the matroid even inside the components. They are components of the
candidate graph and need not be direct summands of the matroid.
