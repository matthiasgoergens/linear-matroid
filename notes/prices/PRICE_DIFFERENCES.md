# Encode the jumps of dual prices along an exchange forest

For minimum basis optimisation the useful coordinates can be
[dual prices](PRICE_BANDS.md), even when a long sorted subsequence
would be expensive. Here are two ways to describe them. Both allow
a different choice of coordinates on each input.

Use strict ranks r(x) from 1 to n and the true optimum G. Draw an
arrow x → y from a winner to a loser for each feasible exchange at G.
Choose integer gaps p in [0,n] satisfying on every arrow

    r(x) ≤ p(x) ≤ p(y) < r(y).

One always exists. Use r(x) on winners and r(y)−1 on losers.
The freedom to choose a better one is important.

**The result.** If either bill below is ≤ Bn for a fixed B, we
can predict a basis missing at most εn winners in deterministic
O_{B,ε}(n) comparisons. The tree receives no prices, basis or order.
The guarantee need only hold on the input at hand. If this condition
holds for every input on the minors in both orientations, with a
uniform B, [prediction and repair](../repair/PREDICT.md) give exact
expected linear comparisons. The choice of bill can vary.

Indeed any O_B(n)-bit code gives a menu by enumeration, and
[price search](PRICE_CHAIN.md#the-price-criterion-for-arbitrary-matroids)
works for the union of the menus. Price search actually certifies
all arrows outside εn exceptional vertices. It also works when the
code covers only a selected subgraph. In particular one can use the
[hidden fraction criterion](RECIPROCAL_PRICES.md#a-hidden-fraction)
on the arrows incident to a positive fraction of losers.

## 1. Differences

Replace each distinct price by its zero-based index z among distinct
prices. Write h for their number. Take any spanning forest F of
the underlying undirected exchange graph. Write c for its number of
trees including isolated vertices. The first bill is

    n + c log₂(1+h) + Σ_{xy in F} log₂(1+z(y)−z(x)).             (1)

Orient edges as in the graph for this formula. The best F can depend
on the prices. A graph of extra arrows described in O(n) bits may
also be used for encoding if z is weakly increasing on it. The extra
arrows need no relation to actual weights. Original exchanges must
still satisfy the displayed price inequalities.

**Proof.** Send G and the bit set of used gaps. Select the first
minimum spanning forest in public tie order with edge weights
z(y)−z(x). Kruskal minimises the log sum as well since the transform
is strictly increasing. The forest costs O(n) bits even if the graph
is dense. Send in-degrees and out-degrees in unary. Every forest
with the same degrees has the same total untransformed weight by
summing signed vertex contributions. So the first forest with these
degrees is the chosen one. This is the
[contact forest trick](../entropy/CONTACT_FOREST.md#1-an-exchange-forest-in-at-most-4n-bits).

Root each tree publicly. Send the root values and nonnegative jumps
along all edges in a public order. The arrow direction determines
whether to add or subtract. A jump j needs at most 2+2 log₂(1+j)
bits by sending floor(log₂ j) in unary followed by one more than
that many binary digits, with length parameter zero at j=0.
Thus (1) suffices up to an absolute factor.

**Repeated long jumps.** Alternatively count occurrences of each
jump size 0 through h−1 in unary and send the sequence by its
multinomial index. This costs O(n) plus at most (n−c) times the
empirical entropy of the jumps. Use the same forest as above.
Root values can be coded separately by their histogram too.
An empty sequence costs zero. One need only minimise ordinary
forest weight here, since the entropy estimate refers to that
specific tie-broken forest.

## 2. Stopped words and active components

Encode each z by the length-L binary expansion, L = ceil(log₂ h).
For each label choose any prefix length j(x) from 0 through L.
A header of A bits under a fixed public prefix code gives all
lengths and a rule to
recover z from its prefix and the label. For instance the omitted
suffix might be all zeros, or an index might be a leaf of a
communicated binary search tree, using its path as the word instead.
More generally take any binary words of known lengths ≤ L whose
lexicographic order on disjoint prefixes agrees with z and which
determine the indices given the header. Use an order-preserving
choice on ties too if needed, so that on every graph arrow the
two words either overlap by prefix containment or point forward.

For each d from 1 through L, keep labels with j(x) ≥ d. Keep edges
between them only when their first d bits agree. Let c_d count
weak components including singletons in this graph. A second bill is

    n + A + Σ_d c_d.                                           (2)

It applies to any directed graph given by the header with the
stated word property, provided overlapping unequal lengths on
arrows always permit the sentinel convention below. In particular
it always applies to the bipartite exchange graph.

**Proof for exchanges.** Extend words to length L in a four-symbol
alphabet. The ordinary digits are 1 and 2. After stopping, winners
repeat 0 and losers repeat 3. Thus every arrow points weakly forward,
even across a prefix containment. Read these strings as base-eight
integers and recover one minimum spanning forest by degrees as above.
At each depth d all within-prefix edges have strictly smaller length
than all crossing edges. Indeed the suffix range is at most
3(8^(L−d)−1)/7, less than half the unit at the last retained digit.
Kruskal therefore preserves each prefix's components. Stopped words
cannot share a d-prefix with active ones. For a general directed
graph the same proof works if the header supplies one of the two
sentinels per label making the extended strings monotone.

Root the forest publicly. At a root send the full unextended word.
At a child copy the common prefix of its word and its parent's,
then send just the remaining digits. Announce the number of new
digits in unary. The child length tells the decoder how much to
copy. The total number of literal digits is exactly

    Σ_x j(x) − Σ_{edges} common prefix length = Σ_d c_d.

Indeed at level d the subtraction counts precisely the forest edges
on the active vertices sharing d bits. Each surviving component is
a tree. The unary delimiters cost at most n more bits plus the same
number of literal digits. This proves (2).

[Forecasting stopped words by volume](PRICE_VOLUME.md) gives an
alternative when the useful auxiliary structure changes with d.
The fixed-graph proof above needs no random mask.

## A separation from learning a long sorted subsequence

Take a perfect binary tree with m nodes. Give each node a group of
b winners and b losers, with b growing, say b = ceil(√log₂ m).
Represent winners by unit columns over the binary field. Each loser
column is supported on all winners of its node and its parent, using
just its node at the root. Visit nodes in preorder, independently
choosing which child goes first. At each node list the winners then
the losers, with independent uniform permutations inside both halves.

Every winner precedes its exchange neighbours, so the displayed
basis is optimal. Use the middle gap of each group as its price.
Inside each group all vertices connect at zero cost. A parent-child
edge costs at most log₂(1+subtree size of the parent) in (1).
There are O(m/2^k) nodes of height k, charging O(k+1) each, so
the bill is linear. Sending a full numeric gap separately for each
group would cost Θ(m log m).

By contrast no menu of exp(O(n)) sorted subsequences can guarantee
even one correct list of length αn for fixed α > 0 on this support.
For a fixed proposed list selecting a_i labels in half i, its chance
of success is at most 1/∏ a_i! by the independent permutations.
At least αn/2 selected labels lie in halves with a_i ≥ αb/2, so
this is exp(−Ω_α(n log b)). Take a union bound. The example separates
description criteria only. The basis is fixed and the tree order
itself is easy to describe.

For disjoint parallel pairs with each pair consecutive, a price is
forced at each pair's own gap. Their arbitrary shuffle still costs
sorting to describe numerically. This rules out relying on one global
price vector alone. Optimisation can compare the pairs locally.

## Verification

[ContactForest.lean](../../LinearMatroid/ContactForest.lean) checks
recovery from signed degrees. [PriceDifferences.lean](../../LinearMatroid/PriceDifferences.lean)
checks the integer code and unique reconstruction along a traversal.
The forest selection, component identity and applications above are
written arguments.

The [finite check](../../scripts/check_price_differences.py) exhausts all
25,287 forward assignments on two winners and two losers, all
subgraphs and all words of length at most two. It checks degree
recovery, literal reconstruction and the component identity.

## When components subsume the mask estimate

For the natural projection in [the volume code](PRICE_VOLUME.md),
take G as the header basis, keep all its exchange edges, and assume
the above sentinel condition. At each d, G on the active labels is
a basis after freezing the inactive labels to G. Its fundamental
graph is induced, since a swap lifts by restoring the contracted
winners. All surviving arrows go weakly forward on the d-bit
prefixes. Thus this basis is greedy for those buckets, with
winners first on ties. Equivalently every bucket prefix is spanned
by its winners, since it contains the whole fundamental support of
each of its losers.

Consequently each bucket minor has precisely the internal fundamental
graph at its portion of G. Earlier winners span the earlier buckets,
and later winners are independent over the current prefix, so
freezing the other buckets to G gives this same minor. Its connected
components are exactly the weak components of that graph by the
[projection lemma](../structure/HIDDEN_HIERARCHY.md#why-actual-cuts-respect-the-hidden-tree).

Distances to bases add across components. In each nonempty component
expose all but one sample bit. At most one value of the last bit
attains the component rank in cardinality. Thus the exponential
weight has mean at most 1−δ/2. Independence gives

    K_d ≥ c_d log₂(1/(1−δ/2)).

So the component estimate always suffices when this particular
volume estimate does. This includes forecasting the full order with
the original matroid, using ranks as words, without any early stops.
For example, connected interval minors throughout a balanced
dyadic tree suffice for deterministic linear sorting. There are
only O(n) occupied nodes, and the forest code gives a short
permutation description for [weighted insertion](../pivots/FORECAST_CODE.md#2-use-the-code-without-receiving-it).
No promise is needed by the tree, since every permutation has a
description using its own optimum. The volume route retains the
freedom to change the auxiliary matroid at every level.
