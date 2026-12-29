# One price per reciprocal pair

[Relaying prices](RELAY_PRICES.md) uses nonreciprocal vertices to
describe the gaps, even when the root poset is an antichain.

[Covering losers](../layouts/LOSER_COVER.md) handles the opposite extreme
where nearly every label belongs to a reciprocal pair.

[Reciprocal width](../structure/RECIPROCAL_WIDTH.md) showed that every exchange
interval contains a reciprocal interval. To use this for **hidden**
prices we need to know which interval to use, without sending the
weight order. Two multiplicity vectors suffice. This combines
[price search](PRICE_CHAIN.md) with the grouping idea from
[packet sampling](../packets/PACKET_MENU.md).

## The groups

Fix a strict cheap-first order, with positions 1 through n. At the
true greedy basis G draw exchanges x → y from winners to losers.
We may take just the edges incident to a chosen subset of losers,
omit a chosen subset of winners, and discard edges already certified
by public comparisons. Ignore isolated vertices for the construction.
Write a(x), b(y) for the positions, so a(x) < b(y).

* f(y) is the latest winner adjacent to y.
* g(x) is the earliest loser adjacent to x.

Send G and the two vertex masks. The graph is now known. Send the
multiplicity of each output of f and of g, in unary with terminators.
The total bill so far is O(n) bits. For f, any different assignment
to neighbours strictly decreases the sum of the chosen positions,
yet the counts fix that sum. For g use the opposite inequality.
Thus unweighted search recovers both maps. These are hypothetical
messages used to enumerate a menu. The algorithm receives no advice.

From y iterate y ↦ g(f(y)) to a fixed point R(y). Each change
strictly decreases b and weakly increases a of the chosen winner.
So for **every** edge x → y, putting i = R(y),

    a(x) ≤ a(f(i)) < b(i) ≤ b(y).

There is one group per reciprocal pair (f(i),i). Let h count them.
Every winner adjacent to *any* member of a group is cheaper than
*every* member. This permits two different applications.

## A small menu, even with many distinct partners

Choose a gap q(i) in [a(f(i)), b(i)) for each root i. Give y price
q(R(y)) and x the minimum of its neighbours' prices. Thus

    a(x) ≤ p(x) ≤ p(y) < b(y).

Using the price of R(g(x)) for x can fail. In the order
x₀,x₁,y₁,x₂,y₂,y₃ give x₀ neighbours y₂,y₃, x₁ neighbours y₁,y₃
and x₂ neighbour y₂. Then x₀ goes to y₂ while y₃ goes to y₁,
whose entire gap interval is earlier.

Build a partial order Q on roots. Add i → R(y) whenever f(i) → y
and i differs from R(y), then take transitive closure. This strictly
increases a(f(i)). Indeed f(y) cannot equal f(i), as then the next
step would reach i. Write w for the width of Q, e(Q) for the number
of linear extensions, and d for the maximum number of disjoint edge
intervals. Only root intervals are needed to compute d given the
order, by containment. For h positive either code works.

1. Send the set of root winner positions as an n-bit mask and their
   order as one of e(Q) extensions. Use each left endpoint as q.
   There are at most w choices at each step.
2. Stab the root intervals with d gaps. Repeatedly take the last gap
   of the earliest ending remaining interval and remove all intervals
   hit. The intervals forcing these choices are disjoint, proving
   optimality. Send the gaps as an n-bit mask. Assign each root the
   first gap at or after its start. This assignment is weakly
   increasing on Q. Send its index among the T(Q,d) weakly increasing
   maps to 1,…,d. On a partition into chains of lengths sⱼ we have
   T(Q,d) ≤ ∏ⱼ binom(d+sⱼ−1,sⱼ), by counting each chain separately.

With one bit for the code choice, the extra cost beyond O(n) is

    min(log₂ e(Q), log₂ T(Q,d)) ≤ h log₂ min(w,d).

Take zero for the empty graph. All counts can be computed from the
decoded graph, maps and mask. Enumerate every record fitting a public
bit budget, rejecting invalid encodings. In particular h = O(n/log n)
suffices for a linear bit budget with no public partition. If no edges
were discarded except by vertex masks, an antichain gives an induced
matching of reciprocal pairs. Contract all other winners and delete
all other losers to get that many parallel pairs in direct sum.
Discarding certified edges can invalidate this minor argument.

**Separation of counts.** Take t winners in increasing index order,
then t losers in decreasing index order. Join xᵢ to yᵢ and, when
present, yᵢ₊₁. This is a binary example with identity basis and
column yᵢ supported on i and (when present) i−1. The images of f and
g have sizes t and t−1 for t ≥ 2, yet all walks reach yₜ. Concatenate
m disjoint copies with t = ⌈log₂ m⌉ ≥ 2. Now h = d = w = m, both
image sizes are linear in n, and h log₂ m ≤ n/2. This separates the
counts only. The direct sum itself is easy to recognise.

## A hidden fraction suffices

Here is a sufficient condition for **exact expected linear comparisons**
with free unweighted work. Fix constants 0 < δ ≤ 1 and C. On each
nonempty minor in either orientation and every order, suppose we can
choose a side (dualise and reverse if needed) and at least δn actual
losers such that their incident graph has the above extra cost ≤ Cn.
We may even omit up to εn winners, where ε = δ/200. Isolated selected
losers still count. Any public comparison preparation used for dropping
edges must itself cost O(n) comparisons and ensure the condition.

Run [price search, sections 1–3](PRICE_CHAIN.md) with accuracy ε
in both orientations on the enumerated menus. Include a dummy vector
if necessary. For the true record every requested edge is now certified
apart from edges touching at most εn exceptional labels. This is the
edge statement of the chain proof, which uses the price inequality
only on the edge being protected.

By [inversion matching](../exchanges/EXCHANGE_PACKING.md), **every** completion
takes at most 2εn of the selected losers. Each such gain must use a
different reversed exchange, paying an exceptional endpoint or an
omitted winner. Search over both sides and all sets of size ⌈δn⌉ for
*any* set S with this property, by enumerating completions. The true
witness proves existence. This step does not need to recognise G.

Delete S on that side and recursively predict on the deletion, starting
with the empty prediction on empty input. Extend the predicted basis
arbitrarily to the old rank by unweighted augmentation. The optimum
of the deletion contains every surviving true winner, by greedy.
Hence the misses increase by at most 2εn. Complement back on a dual
step, which preserves the number of misses for equal-size sets.
Sizes sum to at most n/δ, so this deterministic predictor costs O(n)
comparisons and misses at most n/100. Apply [fresh prediction and
repair](../repair/PREDICT.md). The sufficient condition remains unproved for
general matroids. Even independent pairs in consecutive order have
h = d = w = n/2 before preparation, with no precedence between roots.

## A second use without numeric prices

For the full exchange graph replace the equal-f groups in
[repeated exchange prices](../packets/PACKET_MENU.md#repeated-exchange-prices)
by equal-R groups. The same proof works since every group member
is dearer than f(y). More generally use all z with
R(y) ≤ R(z) in Q, by strict increase of the root starts. These sets
are known given the record. With the same public neighbourhoods and
scale s, the expected misses are at most εn plus the number of
nonloop losers with fewer than ⌈ηs⌉ cheaper such witnesses in their
neighbourhood. No order of the roots is transmitted here.

## Checks

[Lean](../../LinearMatroid/ReciprocalPrices.lean) verifies decoding from
equal multiplicities expressed as permutations, the walk, the price
inequalities given neighbour minima, the group witness, strict
precedence and the arithmetic of the recursive error budget. The coding bounds, sampling and matroid reductions above
are written arguments. [The checker](../../scripts/check_reciprocal_prices.py)
exhausts all forward graphs and orders on two labelled triples and
tests the path example.
