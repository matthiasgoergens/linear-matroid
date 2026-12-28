# When a hidden matching must nest

The [proxy budget](PROXY_BUDGET.md) groups chronological reports
by an extremal exchange partner. Here the groups can instead come
from **any assignment of monotone prices**, even on a subset chosen
after seeing the run. This includes arbitrary matchings satisfying
a path test. No assumption about hard priors is needed.

Fix any order prior and do the [sequential experiment](../entropy/PROBE_REPLAY.md#4-generating-fresh-answers)
with m ≥ 8, starting with the empty chain. It costs (m+O(1))n
comparisons. An initial public preparation P is allowed. Process
each label once. Use the public conditional distribution to isolate
gaps with probability above 2^(−m) and greedily group the remaining
gaps into consecutive reports of mass at most 2^(−m). Insert every
heavy hit into the chain. We study the other labels. Their reports
are open brackets between chain members or sentinels. Write I(v)
for the integer ranks strictly between those boundaries in the true
order. This includes internal pivots, if any. It always includes v's
rank. Treat the order as strict by breaking ties by ID.

At the true minimum basis G write y → x when y is a winner
exchangeable for loser x. A pair is **nested** here if the later
report lies strictly inside the earlier one at both ends and its
rank count is strictly less than 1/K times the earlier count,
for an integer K ≥ 1 with K+2 < 2^m. Set b = m − log₂(K+2).
The word 'later' refers to processing time, independent of weight.

## The matching theorem

Take any matching of exchanges between off-chain labels. Index
its pairs (yᵢ,xᵢ) by i. Draw an arrow i → j whenever yᵢ can be
exchanged for xⱼ at G, including all arrows between matched
endpoints, regardless of bracket overlap. Let

    [Lᵢ,Uᵢ] = I(yᵢ) ∩ I(xᵢ).

Use maximum of the lows and minimum of the highs, allowing an
empty intersection. Call the matching compatible if

    Lᵢ ≤ Uⱼ whenever i can reach j, including i = j.             (1)

**Theorem.** Colour the pairs in any way so each colour separately
satisfies (1) on its induced graph. Let B be the number of coloured pairs
that are not nested. Suppose the vector V specifying just a colour
or blank at each **label** can be sent at expected cost C bits
given P,G. Then

    b E B ≤ 10n + C.                                            (2)

Neither the matching nor the price values are sent. In particular,
even the *maximum* number of nonnested pairs one can pack in k
compatible matchings with disjoint endpoints has expectation at most
(10+⌈log₂(k+1)⌉)n/b. All choices may depend on the order and the
transcript. There is no computational efficiency requirement.
For K = 2^⌊m/2⌋ and fixed k this is O(n/m).

### Why paths are the right test

A compatible colour has one integer price pᵢ per pair inside both
reports, nondecreasing along every arrow of the colour. Necessity
of (1) follows by transitivity. For sufficiency take the largest
L among predecessors including the pair itself. Unlike an
[LP price](PRICE_BANDS.md), this price need not be between the
actual keys. Only inclusion in the two reports matters.

Given just the two sets of endpoints of each colour and G, take
the union of **all** perfect matchings in the induced exchange
graph of that colour. Each edge goes from a price to a weakly
larger one. The sum of differences in any perfect matching is
zero since the original one has equal prices on its pairs and
the sums depend only on the endpoint sets. Every possible edge
is therefore tight. Each connected component of the union has one
common price. It can merge any number of original pairs. It cannot
split a pair.

### The chronological code

Send G in n bits and V using its stipulated code. During replay
send the actual rank of each new chain member. These messages
cost at most 8n bits even if the whole ground set is inserted.
Indeed count labels strictly before the insertion. Split the
known span a+c of counts, initially n with sentinels 0 and n.
Send a direction bit and the gamma code of 1+min(a,c). This
takes ≤ 2 + 2 log₂(1+min(a,c)) bits. By

    (1+min(a,c))(1+a+c) ≤ 2(1+a)(1+c)

and log₂(1+s) ≤ s for integer s ≥ 0, the sum of the logarithms
is at most the insertion count plus n. Thus even 6n bits suffice.

For each decoded component maintain the intersection of its
reports so far, initially [1,n]. Every update preserves the
common price. Mark an update if its report contains either old
endpoint or retains at least 1/K of the old intersection. Send
the mark mask in n bits. At a marked label the decoder knows
a list of at most K+2 reports, since possible report intervals
are disjoint. At an unmarked label the report is strictly inside
the entire previous intersection and shrinks it by a factor
greater than K. Hence every nonnested pair has its later endpoint
marked. Matching disjointness bounds B by the number of marks.

Use the [list coding argument](PROXY_BUDGET.md#paying-only-for-the-sample-order)
with uniform mass on the list at each mark and public conditional
probabilities everywhere else. Marks are light reports, so their
expected savings at b bits each cannot exceed the messages above.
This proves (2). The proof works for connected tight pieces of
arbitrary shape by sending a spanning forest's degrees as in
[SEAL](../general/SEAL.md#2-send-the-partition-in-linear-bits-without-its-order), with another
3n bits. Include only labels whose reports contain their price,
or send a mask of those labels and update just there. For this
extension all edges of the decoder graph must be price-monotone.

## What a failure must look like

Call an exchange mutual when both ranks belong to both brackets.
One can use the smaller intervals [rank(yᵢ),rank(xᵢ)] in the path
test for mutual pairs. A violation now requires a path of length
at least two, since every arrow i → j gives rank(yᵢ) < rank(xⱼ).
In particular if the induced arrow relation is transitive, one
colour suffices. A different sufficient condition is that the
actual pair intervals can be grouped into disjoint consecutive
rank ranges with one common stabbing point in each range. Assign
that point to all pairs in the range. No exchange goes backwards
between ranges.

For example fix any ordered binary tree on the ranks. Colour
a mutual pair by the depth of the first split separating its
keys. At each depth the splitting nodes cover disjoint ranges,
and the last rank of the left child stabs every corresponding
pair interval. Thus if a mutual matching has γn nonnested
pairs in expectation, **even its vector of depths or blanks**
has conditional entropy at least

    (bγ − 10)n − 1 bits given P,G,

by conditional prefix coding. This holds for any fixed tree,
or one chosen from P,G. In fact any compatible colouring has
this obstruction. For a balanced tree the trivial upper bound
is O(n log log n), so this leaves room for large fixed m.

## A comparison consequence

A large nonnested matching of *uncertified* exchanges may include
pairs that are not mutual. We can remove this distinction up to
small vertex covers. Fix η > 0. Spend another O(n/η) deterministic
comparisons by the [mutual sweep](MUTUAL_BRACKET.md) for the free
matroid and budget zero. Include a menu of G, a vertex mask and
the insertion rank code above. These O(n) bits determine which
off-chain exchanges are nonnested. Keep just those edges outside
the mask. The design uses the completed experiment, so its menu
can use the reported brackets and their order of arrival.

In hindsight take the mask to cover all mutual nonnested edges.
A minimum mask has size equal to their maximum matching size by
bipartite matching duality. There are now zero mutual edges in
the requested graph. The sweep certifies every remaining edge
except at ≤ ηn more vertices. Thus if the expected maximum
matching of uncertified nonnested edges after the sweep is
at least (γ+η)n, there must be a mutual nonnested matching with
the depth entropy lower bound above. The algorithm never learns
the mask or true ranks.

This isolates two remaining possibilities, potentially present
together. Much of the ambiguity can follow strictly shrinking
nested brackets. Or incompatible pairs can occur across many
scales, requiring expensive layer assignments. We have no
linear-cost argument eliminating either possibility in general.

[PriceContacts.lean](../../LinearMatroid/PriceContacts.lean) checks the
common-price invariant for walks through the union of possible
edges, the exact preorder test, the minimum detour and the
disjoint-range criterion. [ProxyBudget.lean](../../LinearMatroid/ProxyBudget.lean)
checks the local shrink and list bounds. The coding and comparison
consequences are written proofs.

## A sharp limitation on the number of colours

Even a nested matroid can require Θ(log n) compatible colours for a
matching of mutual nonnested exchanges. Keeping a constant fraction
of the matching still requires Ω(log n) colours. This example is
about the deterministic grouping problem, with given valid brackets.
It does **not** assert that these brackets arise with significant
probability in the posterior experiment.

Use a full ordered binary tree of height h (leaves at depth h).
Give each node at depth j exactly 2^(h−j) private pairs. Lay out
the ranks recursively, reserving a distinct anchor immediately
before and after each node's whole range. Within those anchors put

1. all the node's winners,
2. the two child ranges in order, if present,
3. all the node's losers.

Both members of a private pair have the same bracket given by
their node's two anchors. All private pairs are mutual and
nonnested. Distinct nodes in separate branches have disjoint
brackets. Between ancestor and descendant the ancestor's two
private endpoints are outside the descendant bracket, so there
are no mutual exchanges between different nodes.

Use the nested upper quotas on rank prefixes, the quota of each
prefix being the number of designated winners it contains. Make
anchors loops by adding them separately after forming the nested
matroid on the other labels. The winners form the true optimum
G. A winner y exchanges with a loser x exactly when y precedes x.
Indeed replacing y by a later label can only decrease prefix
counts, and the opposite replacement violates a tight prefix.
Thus the arrow graph between pairs has arrows **both ways** for
any ancestor and descendant, and only forward arrows between
disjoint ranges.

Consider a compatible colour. Below any selected node, all other
selected nodes must be along a single branch. Otherwise two
disjoint descendants would have to share a price through the
ancestor. Conversely that branch condition is sufficient. For
each topmost selected node choose a price in its deepest selected
descendant's bracket, using the node itself if needed. Distinct
such groups have disjoint ranges in order. This works even if
only some copies at a node use the colour.

A colour takes at most 2^(h+1)−1 pairs. If it takes the root use
the geometric sum along a path. Otherwise apply induction in both
children. The matching has (h+1)2^h pairs, so even covering a
fraction f requires at least f(h+1)/2 colours. Depth colouring
uses h+1. [ContactTree.lean](../../LinearMatroid/ContactTree.lean)
verifies the path sum, the two-case capacity bound and the
count for a full cover given that recurrence.

Crucially a large colour alphabet alone does not impose a large
message cost in (2). Here one can fix the entire labelled example
in advance, including the depths. More generally it is the
uncertainty of the assignment that matters. A useful next target
is to predict compatible layers from G and the unweighted exchange
graph even when the best number of colours is unbounded.

[Online merging](ONLINE_MERGE.md) bypasses the colour cost for a
linear-volume cover by chain graphs, including the tree example.

[Group forecasts](GROUP_FORECAST.md) give a bound for all later
endpoints of nonnested mutual edges in a graph represented by
three layers of wires. They require neither a matching nor a
compatible colouring.
