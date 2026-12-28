# Merging hidden prices with thresholds that arrive online

Here is a way around the [many-colour example](PRICE_CONTACTS.md#a-sharp-limitation-on-the-number-of-colours).
No layer colours are needed. The same bound works for arbitrarily
many overlapping chain graphs of linear total vertex count, even
if the graphs are hidden in a short menu. It controls the nonnested
pairs, leaving strictly nested reports as a separate problem.

## The coding lemma

There are p hidden nondecreasing numbers in a known index order.
A client inserts u public thresholds and makes r requests, in any
interleaving. At a request it names an index and wants the last
threshold ≤ that number and the first threshold strictly above it.
Allow sentinels. The next request or insertion may depend on all
previous replies. The decoder sees client actions as they happen.

**The replies cost at most 2(p+u) + 18r bits in total.** This is
a causal prefix code with an encoder knowing the hidden numbers.
The decoder need not know future thresholds, their final sort
order, or the number of operations. Multiple independent clients
can be interleaved at the sum of their costs.

The static version is an ordinary merge word. Sending the final
word up front would be problematic here. To interpret the next
answer one might need to know which ranks are still to arrive.

Maintain disjoint half-open cells of the numeric line. In each
cell keep the sorted public thresholds and the consecutive range
of hidden indices belonging to it. Start with one cell. Public
insertions go into a known cell, ignoring duplicates.

* At a request in a cell, split its threshold list at the queried
  number, putting equality on the left. Send the two lengths given
  their sum. These give the requested neighbours, using adjacent
  cells if necessary.
* Cut the cell at the local predecessor and successor, using the
  cell boundaries when absent. This gives up to three consecutive
  cells. Send the three counts of hidden indices by two binary
  splits. The indices in each child are now known by monotonicity.
  Keep even cells with no hidden indices if they contain thresholds.
  The predecessor itself belongs to the middle cell and the successor
  to the right cell. A duplicate boundary needs no new cell.

For a split into sizes x,y send the smaller side and its size z.
Use a direction bit, unary k = 1 + floor(log₂ z) (k = 1 at zero)
with terminator, then k binary digits. Let Φ(s) = 2 floor(log₂(s+1)).
The charge satisfies

    2k + 2 + Φ(x+y) ≤ Φ(x) + Φ(y) + 6.

Indeed the larger child loses at most one logarithm bit relative
to the parent. Sum over all list splits. Inserting a threshold
can only increase the total potential. Moving the predecessor to
the middle cell just splits one list of length a ≥ 1 into a−1
and 1, which also cannot decrease it. Final potential is at most
twice the total number of items. This proves the bound.

[OnlineMerge.lean](../../LinearMatroid/OnlineMerge.lean) verifies unique
reading of the split messages, the charge, a telescoping ledger for
a growing list and the endpoint implications below. The uncharged
extra split is the ledger’s peel case, using Φ(a) ≤ Φ(a−1)+Φ(1). [Finite checks](../../scripts/check_online_merge.py)
replayed 2,000 adaptive transcripts (91,607 queries), including
repeated prices and ties. The cell invariant and applications are
written arguments.

## Application to hidden chains of exchanges

Do the sequential experiment of [price contacts](PRICE_CONTACTS.md).
A chain graph (Ferrers graph) is specified here by a list of distinct
labels typed as winners or losers. Include exactly the edges from
each winner to every **later** loser. This is equivalent to nested
neighbourhoods on one side. Allow many lists, with the only promise
that each such edge is a feasible exchange at G. We may even use
any edges with the required true weight direction. List order is
unrelated to processing time.

The description specifies every label occurrence and its position,
with roles given by G and all forward pairs in true weight order.
Suppose this description given the initial preparation and G costs
C bits in expectation for a family of total list length s (possibly
random). Consider the largest matching of mutual exchanges
between off-chain labels covered by the lists for which the later report **does not lie strictly
inside the earlier report at both ends**. Write B for its size.
Then

    (m−1) E B ≤ 7n + C + 16 E s.                               (1)

The bound allows a different family on every input. In particular
there is no log of the number of chains, nor any dependence on
the number of compatible colours needed in PRICE_CONTACTS.

**Proof.** Use true integer ranks. In each list give each position
the price equal to the maximum rank of winners up to and including
that position, or zero for an empty maximum. These prices are
nondecreasing. On an edge y → x both endpoint prices are between
the two true ranks, strictly below x. For a mutual edge both prices
therefore belong to both report intervals.

Run an online merge client per list. On each off-chain report first
consider querying that position's price in every list containing it. After the
report insert its two integer interval endpoints into each of
these clients. The total counts are p = s, u ≤ 2s, r ≤ s.
The actual ranks of newly retained anchors are sent as in price
contacts, so the numeric endpoints are available during replay.

At a later endpoint of a counted edge, its interval includes an
endpoint of the earlier interval, since the later position's own
price lies in both intervals and strict nesting fails. Hence one of
the two returned thresholds also lies inside the current interval. This predicts at most two
possible reports because the candidate intervals are disjoint.
Send one bit per list position marking just one such incidence
for each later endpoint. Skip the queries at unmarked
incidences, keeping the insertions. Thus r = B ≤ s/2. Send G
and inserted ranks in ≤ 7n bits, use s mark bits and pay ≤ 6s+18B
for merges. This costs ≤ 7n+16s in total plus the family code.
With public conditional
probabilities at unmarked steps, the list coding argument in
[proxy budgets](PROXY_BUDGET.md) saves at least m−1 bits per
marked step. This proves (1) without transmitting the matching.

For any fixed integer K ≥ 1 the same argument handles the stronger
geometric nesting requirement. Insert endpoints and up to K−1
equally spaced interior grid points, rounding to integer ranks,
so every run of at least |I|/K consecutive ranks in an old
interval I hits the grid. For example insert the first rank of
each of K consecutive pieces of sizes differing by at most one,
skipping empty pieces, and both endpoints. The cost becomes
O(n + C + K E s) on the right.

In the nested tree example the entire exchange relation has one
list. Indeed it can be recovered from G by inclusion ordering of
neighbourhoods, placing each loser just after its prefix of
neighbours. This works regardless of how many compatible colours
are needed. The example is a deterministic grouping obstruction,
not a claim that those reports often occur.

## If the supports themselves are public

There is a stronger conclusion in this case. After a preparation,
suppose the **sets** underlying the lists are known, with total
volume s. Allow the orders and roles within the sets to come from
a public menu of size L. Require the supports and menu to be public
functions of the preparation. Suppose one entry with correct roles and all forward
pairs in true weight order covers the exchanges
of G except for edges already certified and edges meeting k labels.
Then O((s + log₂ L)/ε) further comparisons suffice for a prediction
missing at most k + εs winners (for s ≥ 1).

Run [price search](PRICE_CHAIN.md#1-insert-only-at-forecast-slots)
on one local chain per support, at local ranks. The entire price
proposal on a support of size a costs ≤ 2a bits given its list:
the running maxima are nondecreasing integers from 0 to a. Use
one joint record population with the menu index, all local price
proposals and the local insertion trees. Process the occurrences
in any public order. The proof of the omission bill sums over
occurrences, with total tree cost ≤ 3s bits. Likewise the final
row search uses the same menu of local prices and ≤ s bits for
all retained rank sets. Thus taking b = O((1+log₂ L/s)/ε) leaves
at most εs exceptional occurrences in total. Every covered edge
with no exceptional endpoint has its direction proved on a local
chain. Greedy on any extension now works by inversion matching.
The algorithm never needs to realise the guessed orders.

This gives a linear preparation criterion with s = O(n),
log₂ L = O(n) and k sufficiently small for [repair](../repair/SQUARE_REPAIR.md).
If the supports are hidden too, the algorithm cannot simply run
one local chain for each guessed support. Equation (1) still
applies because it only asks the decoder to do that work.

[Routing prices](PRICE_ROUTES.md) adds paths of inferred directions
and gives matching upper and lower bounds for the cost of describing
Ferrers lists on branching trees.

[The sibling order tradeoff](SIBLING_ORDER.md) rules out obtaining
both linear description length and linear volume for arbitrary
matchings, even if the encoder may use any true directions. It
leaves the posterior-qualified version open.

[One forest for truthful lists](FOREST_LISTS.md) gives the matching
worst-case menu bound at linear volume and reduces the deterministic
nesting cost to O(n log₂(2+log* n)) at fixed accuracy.
