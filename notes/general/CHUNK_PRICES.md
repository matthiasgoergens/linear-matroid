# One extra group of competitors per outsider

Let E be a minor-closed class closed under direct sums, containing the
singletons, with an exact Las Vegas solver costing at most A comparisons
per label in expectation. For a matroid M let t be the largest number
of connected summands outside E in a single direct-sum minor, rounded
up to at least one. Write R(s) for the worst optimal expected comparison
rate per label over matroids of size at most s.

**Theorem.** Exact minimum basis on n labels takes expected

    O(n (1 + A + R(1537t))) = O(n (1 + A + H log₂(2H)))

comparisons on each fixed order, where H = 1 + log* t. The second
bound uses [future trees](FUTURE_TREES.md). The first is an upper
bound even with any available small-instance rate substituted for R.
All constants outside the parentheses are absolute. As usual we
allow exhaustive structural searches and break ties publicly.

For instance suppose an ambient minor-closed class excludes the sum
of t nonempty matroids N₁,…,Nₜ and has rate A on each subclass
excluding Nᵢ. Inside the ambient class take components missing at
least one Nᵢ, also allowing singletons, and close under direct sums.
This is minor closed, and t nontrivial bad summands would realise
the forbidden sum by taking a different Nᵢ in each. This improves
the log t order cost in [SEAL §6](SEAL.md#6-excluding-a-direct-sum)
even for different summands. No dual closure of E is needed.

## How much of the order to send

Work on an m-label minor. Imagine knowing the minimum basis G.
Run [SEAL §§1–2](SEAL.md#1-describe-the-hidden-partition), closing a
component as soon as its projection falls outside E. In detail, start
with isolated winners. Insert outsiders in increasing weight order
and join each to its still present exchangeable winners. Remove the
new component if it closes and call the outsider its trigger. Remaining
components at the end are terminal. Projection to a set means contracting
winners outside it and deleting outsiders outside it. Deleting a trigger
from its projected block leaves a direct sum in E. Terminal blocks
are in E too.

Every crossing exchange b → y goes from a closed block to a later
block. Its trigger precedes y since otherwise b and y would have
joined. Each closed winner precedes its trigger since it has an
internal neighbour. The partition and triggers cost O(m) bits by
the forest degree argument in SEAL. On closed blocks order by
reachability along crossing arcs. An antichain projects to a direct
sum of bad connected blocks, so a public minimum chain cover uses
w ≤ min(t,m) chains by Dilworth's theorem.

In hidden trigger order greedily fill consecutive chunks up to t
labels, taking any oversized block alone. For c chunks, adjacent
sizes sum to more than t, hence tc ≤ t + 2m. Send the number of
blocks on each chain in each chunk in unary, including zeros. The
ones total at most m and wc ≤ 3m. These counts decode by consuming
the next blocks of each chain. Send c and a mask of the absolute
ranks of the last triggers of chunks. This still costs O(m) bits.

## Prices

Price each closed winner at the end rank of its chunk and each
terminal winner at m. For an outsider y find the last chunk j
sending a **crossing** edge to y. Without one use price zero.
If j contains just one block use its end rank. Otherwise use the
previous end rank, with zero at the beginning.

This price is strictly below the rank of y, since some trigger
in j precedes y. The winner price is at least the winner rank.
Thus every crossing b → y satisfies

    rank(b) ≤ price(b) ≤ price(y) < rank(y)

except possibly those sent from j when j has multiple blocks.
Group winners by chunk, with a separate group per terminal block.
For each y the only possible failures including internal edges are
its own group and **one** group of size at most t. In particular
a large group can have failures only on its own outsiders.

## Using an unknown witness

Enumerate the price menu from these O(m) bits. As in
[SEAL §3](SEAL.md#3-prices-pay-only-for-crossing-edges), the
[price search](../prices/PRICE_CHAIN.md) costs O(m) comparisons
and certifies all edges satisfying the displayed inequalities
for the true description except those incident to at most
m/2²⁰ labels. Here and below constants are deliberately loose.

Search freely for any basis B, exceptional set Z of at most that
size, and partition of B outside Z into groups U. Suspend outsiders
in Z by deletion. List in X(U) each live outsider exchangeable with
some row of U for which the row is **not proved cheaper**. Require

* each outsider occurs on at most two lists,
* either |U| ≤ t, or the projection to U and X(U) relative to B
  belongs to E after deleting at most one listed outsider.

The true description witnesses both tests. For a large group all
listed outsiders belong to its own block. Ignored winners are
contracted and omitted outsiders deleted, so after removing the
trigger if present the resulting projection is a minor in E.

If rank is below m/192 predict any basis and stop. Otherwise
discard small groups with more than 1536t listed outsiders. This
loses at most 2m/1536 rows by the list bound. Solve each remaining
projection exactly. Small ones have size at most 1537t. Large ones
cost at most A+1 per label by deleting the marked outsider if needed
and reinserting it by a fundamental circuit scan. The rows span the
projection even without that outsider. Total volume is at most 2m.

Take the union W of these local optima. By [nomination](STAR_GAPS.md#predicting-from-lists-of-competitors)
each nominee wins after suspensions. Indeed every omitted cheaper
live outsider is spanned by the contracted rows and cheaper local
rows. Undoing contraction only helps a winner. Each nominee occurs
at most twice, so

    2|W| ≥ rank − |Z| − 2m/1536 ≥ m/384.

W is independent. Restoring suspended outsiders costs at most |Z|
winners, hence at most |W|/192 mistakes. Contract W and repeat.
True winners after contraction are original winners by diminishing
returns. Mistakes therefore add to at most n/192 including the
terminal call. Sizes decrease geometrically. Complement predictions
on reversed dual inputs, always running the construction on a minor
of the original M. [Fresh repair](../repair/PREDICT.md) gives the
exact bound since t never increases on those minors.

[Lean](../../LinearMatroid/ChunkPrices.lean) checks the separator
budget, price inequalities, two-group and progress arithmetic.
[The graph check](../../scripts/check_chunk_prices.py) exercises
the encoding and price exceptions. The complete transfer is a
written proof. When t is proportional to n this does not improve
the general bound. In particular simply iterating the transfer
would multiply constants at each level.
