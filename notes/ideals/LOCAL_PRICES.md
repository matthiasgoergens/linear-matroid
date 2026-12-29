# One-sided prices from a hidden collection of overlapping sets

A loser y needs a lower bound above its last blocker. The other
members of its group need not have the same last blocker. They
need not even have the same set of possible blockers. And a label
can belong to arbitrarily many groups.

Use a strict cheap-first order w, minimum basis G, and arrows b → y
when b ∈ G, y ∉ G and G−b+y is a basis. Put H = 1 + log* n and
L = ⌈H log₂(2H)⌉. Only weight comparisons cost anything.

## A test for the general problem

After some comparisons let P be their transitive closure. Publish
a catalogue of at most n 2^(CL) subsets, each of size at most 2^(CL),
for fixed C. In the analysis alone do the following.

* Ignore t labels and all incident arrows. Also ignore arrows known
  from P. Call the remaining arrows live.
* Choose at most g ≤ Cn/L catalogue sets. For each chosen set S its
  cutoff is the maximum position of any source of a live arrow into
  S, default zero. **The source need not belong to S.**
* A clean loser is covered if it has no live incoming arrow or
  belongs to some chosen set with cutoff below its own position.
  Count u uncovered clean losers.

**Prediction theorem.** For every fixed ε > 0, an additional expected
O_{C,ε}(n) comparisons suffice to output a basis with at most

    t + u + εn expected misses.

This holds for the best such choices on the actual input before
fresh sampling. The algorithm needs only P and the catalogue.
The same statement works for a public menu of 2^O(n) candidate
subfamilies with g sets each, provided the union of possible
co-members of each label has size 2^O(L).

Thus expected linear preparation on two supplied disjoint bases with
E(t+u) ≤ 0.08n would settle general expected linearity. Take ε = 0.003,
double the misses for wrong bits, then use [shared padding](../structure/SHARED_PADDING.md)
and [ticket replay](../repair/TICKET_REPLAY.md). This preparation is open.
Disjoint pairs with consecutive weights illustrate why P matters.
Each pair needs a separate cutoff if no comparisons have been made,
but comparing the pairs removes every arrow.

## Why overlap is cheap

Consider the covered clean losers with incoming live arrows. Assign
each to the incident chosen set of **least cutoff**, breaking ties
by public set ID. Every assigned y is dearer than its owner's cutoff.
For a live arrow b → y and *any* z with the same owner,

    w(b) ≤ cutoff(owner(y)) = cutoff(owner(z)) < w(z).

In particular this works even if z is cheaper than y. In contrast to
[guarded chunks](GUARD_CHUNKS.md) we require neither a winner prefix
nor a corresponding condition at b's end. We seek a prediction here.

There are just 2^O(n) possible records consisting of the chosen
subfamily, the mask of assigned targets, and their owner counts.
Indeed log₂ binom(F,g) ≤ g log₂(eF/g) for a catalogue of size F ≥ g,
which costs O_C(n) here, and a histogram costs at most n+g bits
by stars and bars. Sum over possible sizes. Each record determines
the **entire assignment**. Enumerate orders on the chosen sets,
assigning each target to its first incident set. Any change from
the true assignment increases the sum of true owner positions,
impossible with equal counts. This is the [unordered prices](UNORDERED_PRICES.md)
argument. We never guess an independent incident set per label.

## Finding witnesses

Discard from the target mask labels with more than 2^(DL) possible
co-members, for sufficiently large constant D. There are at most
n 2^((3C−D)L) of these by counting ordered pairs in the catalogue,
so this costs at most εn/5. Keep the original cutoffs. For the menu
variant take D large enough that no labels need discarding.

Sample m = min(n,⌈Kn/L⌉) labels uniformly without replacement.
For each remaining potential target sort just its sampled possible
co-members other than itself. Request all pairs on each list via
[batched extrema](../../THEORY.md#verification-and-sampling), costing
O(m log₂(2+n 2^(2DL)/m)) = O_{D,K}(n) expected comparisons. Only
sampled keys enter this batch.

Each record forecasts the first sampled *other* target of the same
owner, or blank. The lists give these forecasts for free. Apply the
[sorted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) in O(n)
comparisons so at most εn/5 forecasts in **each** record are unresolved.
Use as lower key the greatest sampled entry proved cheaper in that
list, default bottom. Along P propagate the maximum of all weak
predecessors' lower keys in one batch of n maxima. Break ties by a
public extension of P. The resulting keys respect P and never exceed
true weights, as in [packet menus](../packets/PACKET_MENU.md).

Fix the true record. In each fibre the expected number of targets
before the first sample **including that sample** is at most
(n+1)/(m+1) by the first marked position in a uniform permutation
(extend the fibre to a full list). Equivalently sum the probabilities
that the initial j places miss the sample for j starting at zero.
Hence the expected loss is ≤ εn/5 for large enough K when m < n.
For m = n use each label's own key directly, so no loss is needed.

Every other resolved target gets a key above every live blocker.
Thus any reversed true arrow touches an exception, an uncovered
target, a discarded target or a failed probe including sample loss.
The [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
bounds proxy misses by their total count. Finally predict the proxy
basis to εn/5 wrong bits by [grouped prediction](../general/GROUP_FUTURE.md).
There are k ≤ m+1 different keys including bottom. Its cost
O_ε(k H log₂(2Hn/k)) is O_{K,ε}(n), using H log₂(2L) = O(L)
and capping k by n. This proves the theorem.

## An exact bound for quota presentations

Suppose independence is given by f upper quotas on possibly overlapping
sets of size at most 2^(CL). Assume this system defines a matroid.
For every fixed η > 0 we get exact expected

    O_{C,η}(n + f L^(1+η))

comparisons, including for any minor with the original parameters.
The number of incidences can be much larger. This is a comparison
bound with potentially enormous unweighted searches.

Every loser y has a fundamental circuit. Some row is violated on
that circuit, and by minimality it contains the entire circuit and
has cap one less than its size. It is tight at G. Choose all tight
rows. For any loser in a tight row, every exchange source belongs to
that row, since exchanging from outside would violate its quota.
Thus its cutoff is at most the dearest winner in the row. The row
witnessing y's circuit has only cheaper winners, so y is covered.
Minors preserve the presentation by fixing a basis of contracted
labels and subtracting its occupancies, then restricting the rows.

Here is the stopping argument. Use L of the original n throughout,
including for the sampling and list sizes. At a node of size v ≥ fL
the theorem applies with v replacing n and this larger scale L
(the grouped solver only gets cheaper, and m = v is allowed).
Take f ≥ 1, the empty presentation being free. Use [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
with fixed reciprocal integer rate p small enough that ρ = 4p < 1 and 4 ≤ ρ^(−η).
Take ε ≤ p²/2. The expected total child size is at most
(2p + (2/p−2)·2ε)v ≤ ρv. There are at most four children.

Stop below f or at depth d = ⌈log_{1/ρ} L⌉ and use the
[general exact solver](../general/FUTURE_TREES.md) at O(L) expected
comparisons per remaining label. The depth frontier costs O(n)
in expectation. Nodes below f cost O(fL) each.

In the intermediate range f ≤ v < fL increase the sample to
min(v,⌈Kf⌉). The expected first-sample loss over all owners is
at most f(v+1)/(Kf+1) ≤ 2v/K unless using the whole input, in
which case use the exact keys directly. The record length is O(v)
since there are only f public sets. The pair batch costs O(fL)
since v/m ≤ L and f ≤ v, and grouped prediction also costs
O(f H log₂(2HL)) = O(fL). Thus the same contraction holds at
a cost O(v+fL) per node. The geometric total of expected sizes
is O(n), and there are O(4^d) = O_η(L^η) nodes. This proves the
claimed bound.

[Lean](../../LinearMatroid/LocalPrices.lean) checks histogram decoding,
the common witness inequality, the proxy exclusion step from
fundamental supports and the bound for a fixed short prefix per
fibre. It also checks the contraction arithmetic and the four-child
surcharge recurrence. The sampling, matching application, quota
reduction and full comparison bound are written arguments.
