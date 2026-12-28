# One outstanding loss per gap

[Recursive simulation](DEPTH_SCAN.md) now handles every fixed
maximum deficit, including long arcs around shorter ones.

The [public layout bound](LAYOUT_SLACK.md) pays for every label at
every repair level. When every gap has deficit at most one we can
eliminate that overhead completely, even while recovering **all**
prefix answers.

**Theorem.** Given any ordered list of n elements of a matroid, use
expected O(n) weight comparisons to decide whether

    r(Aᵢ) − |G ∩ Aᵢ| ≤ 1    for every prefix Aᵢ,

where G is the true minimum basis with public tie breaks. If yes,
return the exact greedy bases of all restrictions to prefixes as
an insertion and replacement log. If no, exhibit a violating gap.
This is offline, with free structural work and arbitrary comparisons.

## The arcs of the exact scan

Insert in layout order. A rank increase simply adds the new element.
Otherwise take the heaviest element of the new element's fundamental
circuit against the current optimum. Reject the new element if it is
heaviest, otherwise replace the heaviest old member b by the arrival x.
This is the standard incremental greedy update. Indeed at every price
threshold the old basis below threshold spans all old labels below it.
The new label, if below threshold, raises that rank exactly when its
circuit is missing an old member above threshold. The stated update
therefore fills every threshold to rank.

Draw an arc b → x for a replacement, using positions in the layout.
An arc crosses the gap after i labels when b is in the prefix and x
is outside. **The number of arcs crossing the gap equals its deficit.**
All old winners that disappear do so exactly once, and no old loser
can ever enter. Thus the total arc length also equals the area F of
the layout.

In particular, immediately after a replacement at t, the gap just
before t has already spent one loss. At width one, no label strictly
before t can ever be evicted again. Keep t itself available. A chain
of replacements may have arcs touching end to start.

## Search ahead until the next replacement

Speculatively ignore all possible victims strictly before the last
replacement position, initially ignoring nothing. Keep the full
structural basis, including ignored labels, when forming circuits.

In an epoch starting immediately after a replacement, try successive
batches of 1, 2, 4, … arrivals, truncated at the end.

* Simulate the batch assuming no replacements. Include rank increases.
  This fixes every circuit without any further weight comparisons.
* Remove ignored labels from the **queries**. Each circuit still
  contains the new label. Request all remaining maxima together by
  [batched set maxima](../../THEORY.md#verification-and-sampling).
* Commit through the first replacement, discard the speculative
  suffix and start a new epoch. If none occurred, keep doubling.

In a batch of width w there are at most w requests on at most 2w
keys, counting the previous replacement and the earlier arrivals of
the epoch. The expected cost is O(w), using fresh randomness. If an
epoch consumes g arrivals, even its last nominal width is at most g.
Hence every epoch costs expected O(g), including discarded work.

## One audit checks the entire trajectory

Save the **full** circuit for each dependent insertion actually
committed, including rejected arrivals. Ask all their maxima in one
batch on n keys. Rank increases need no check. If the scan passes,
it is exact by induction. The arcs cannot overlap in a gap by the
cutoff rule, so the promise holds.

Otherwise take the first disagreement. All preceding decisions were
exact. The true victim is strictly before the latest replacement t,
so this arc and the one ending at t both cross the gap just before t.
This gives the claimed witness without computing the final basis.
One can fall back to the general solver if the final answer is needed.

## Count replacements instead of positions

For a replacement b → x count the other replacement arrivals strictly
between b and x. Let K be one plus the maximum such count, defaulting
to one. **All prefix answers cost expected O(nK)** without knowing K.

Try k = 1, 2, 4, … until the audit passes. Keep keys from the kth
most recent replacement onward, or all keys if fewer have occurred.
A first disagreement would have at least k intervening replacements.
Conversely a successful scan proves K ≤ k. Thus the first passing
guess is less than 2K.

For each epoch let a be the number of previous positions retained
at its start. Start the doubling schedule at max(1,a). Width w now
uses at most a + 2w keys and the last nominal width is at most a + g
for a nonempty epoch. The sum of a over epochs is at most kn. Indeed
it is bounded by the sum of the last k completed epoch lengths at
each start, with each position counted at most k times. This proves
the bound. One can always cap it by interleaving ordinary sorting.

K need not be bounded at width two. Place one parallel pair around
a long sequence of disjoint parallel pairs, with the cheaper member
of each arriving second. The final replacement spans all the inner
ones. This example is easy by direct sums, but it shows exactly
where the argument stops. In the other direction, K = 1 allows a
single arc of arbitrary length and a basis completely disjoint from
the layout basis.

[Lean](../../LinearMatroid/RetireCut.lean) proves the retirement rule from
rank axioms and the rolling sum estimate. The algorithm and expected
cost use written arguments. The [executable check](../../scripts/check_retire_cut.py)
uses naive maxima as a stand-in for each batch, checks the batch
budgets and compares against from-scratch greedy on all prefixes.
It does not implement the fast maxima routine.
