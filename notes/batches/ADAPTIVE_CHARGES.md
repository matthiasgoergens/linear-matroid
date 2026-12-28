# Choosing the row tree after the comparisons

The [tree of charges](TREE_CHARGES.md) gives a cost for any hierarchy
of predicted winners. Here we compete with a hierarchy chosen **after
seeing the whole order**. The price of adaptation depends on the hit
lists at a few cutoffs. In particular we need no estimates at all for
the rows that the benchmark discards completely.

## What can be chosen

Fix the comparison transcript, guessed basis H, eligible sets and
public possible hit pairs as in the tree theorem. For each row x let
C(x) be its possible hit list before testing prices. The true hits
are the members of C(x) cheaper than x. An eligible block for y is
a set of rows all eligible for y.

A plan keeps W ⊆ H, chooses **any** tree on W and buys b slots. Each
slot names an outsider y and an eligible node. Every hit at a retained
row must be covered by a slot naming that outsider at an ancestor of
the row, possibly the leaf. The tree theorem limits mistakes to b.
The score is |W| − k b for a fixed penalty k, typically 96. Both
the choice of rows and the tree can depend on the weights. Dropping
a row may allow previously separate slots to merge.

Partition H publicly into types. Within a type i the rows have
identical Cᵢ and identical eligibility for each outsider. Singleton
types always work. Write mᵢ for the type size. Give each type a
forecast Gᵢ ⊆ Cᵢ, optionally empty. All these choices may use earlier
comparisons. Freeze them for the following guarantee.

For a plan, ignore types absent from W. In each remaining type let
xᵢ be the **dearest retained row**. Write Nᵢ for its true hits. Define

    E(W) = Σᵢ |Gᵢ △ Nᵢ|.

With empty forecasts this counts hit incidences once per retained
type and outsider. A thousand rows of the same type can all share
the same thousand suspects for a charge of a thousand.

**Theorem.** For integers D,L ≥ 1, an algorithm returns a certified
plan of score at least

    max over all plans ( |W| − k b − E(W)/L ) − |H|/D.

On each fixed order the expected comparison cost is
O(n log(2 + DL)) for n ground labels. The score bound holds on
every run. Unweighted optimisation may be exponential. There is no
charge for the number of candidate trees.

Consequently it suffices on every two-basis input of rank r to
prepare types and forecasts in expected linear comparisons such that
some hidden plan has expected score at least γr and expected E(W)
at most Cr, with fixed γ > 0 and C. Take D and L large enough in
terms of these constants. The [noisy repair reduction](../certificates/NOISY.md)
then applies at k = 96. We have no such preparation for all matroids.
For arbitrary dense lists with poor forecasts a tree fixed in advance
may still give a much better guarantee via grouped pivot descent.

## Why one representative works

Suppose a plan has a row x. We may replace it with as many rows as
we like provided each new row has a subset of its demands and is
eligible everywhere x was eligible. Replace a leaf by a subtree of
copies. More generally map each new row to any old representative
satisfying those two conditions. Pull the old tree and paid nodes
back along this map, ignoring empty nodes. Nested and disjoint sets
stay nested and disjoint. Every new demand is covered and every
purchased block is still eligible. No extra slot is needed.

Thus if the benchmark retains t rows of one type we could replace
them by the t cheapest, mapping all of them to the old dearest one.
The argument works simultaneously in every type and does not need
to know the identities of the erroneous predictions.

## Algorithm

For each type of size m, offer the empty choice and prefixes of its
cheapest rows ending at ranks

    floor(j m / D),    j = 1,...,D,

ignoring zero and duplicates. Find these unordered prefixes and
their last rows by multiselection. The last row of an offered prefix
is its cutoff r. We will attach the same conservative hit list to
every row of the prefix.

Set B = Lm. Request the B+1 cheapest candidates outside the forecast
and the B+1 dearest inside it, always within Cᵢ and capped by the
available counts. Call the results U,V respectively. Compare every
offered cutoff r with these returned candidates.

* Reject the offer if more than B labels of U are cheaper than r.
* Otherwise report the positive tests in U, together with the
  entire forecast except the members of V dearer than r.

An accepted report contains every hit at r. Indeed a cheap candidate
omitted from U outside the forecast would force B+1 positive tests.
Inside the forecast we remove only verified negatives. Every earlier
row of the type has a subset of the hits at r.

Now maximise score over the accepted offers, their trees and their
purchased slots, requiring coverage of the reported lists. Include
the empty solution. This uses no further comparisons. One can work
on just one representative per accepted type, with benefit equal
to its retained count, by the same leaf replacement argument.

## Why rounding does not amplify forecast error

Fix any benchmark plan. Drop a represented type if either side of
its forecast difference at xᵢ has size greater than B. All such
types together forfeit at most E(W)/L rows.

In each surviving type round its retained count t down to the
largest offered rank at most t. The loss is at most m/D since
successive ranks differ by at most ceil(m/D) and t is integral.
If this leaves a nonempty prefix its cutoff r is no dearer than xᵢ.

There are at most B positive surprises at xᵢ, hence also at r.
The offer passes. Every reported positive test belongs to Nᵢ.
The interesting case is an **untested** forecast member. If it did
not belong to Nᵢ, the B+1 dearest forecast members would all be
absent from Nᵢ too, contrary to survival of the type. Thus

    actual hits at r ⊆ reported list at r ⊆ actual hits at xᵢ.

There can be arbitrarily many more false positives at r than at xᵢ.
We never try to correct all of them. Map each offered row to xᵢ in
the old plan. The sandwich permits this even with the reported lists.
Summing the two losses proves the guarantee.

## Comparisons and verification

Multiselection by recursively selecting the middle requested rank
costs O(n log(2+D)) comparisons across types. The two directions of
[batched selection](BATCH_SELECTION.md) request O(Ln) candidates in
total, costing expected O(n log(2+L)). The tests against all cutoffs
use a public graph of O(DLn) edges once the selections are known.
[Comparison graph correction](BUCKET_GRAPH.md) gives the stated
bound with fresh coins even with arbitrary initial guesses.

[Lean](../../LinearMatroid/AdaptiveCharges.lean) checks the inverse-image
construction (`pull`), the resulting slot count bound (`mistakes`),
and both sides of the forecast sandwich and the acceptance condition
(`safe`, `rounded`). The search, rounding arithmetic and comparison
accounting are written proofs.
