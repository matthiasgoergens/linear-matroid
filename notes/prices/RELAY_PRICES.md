# Communicate a price only where the two extremal choices meet

[The number of local lists](../lower-bounds/PRICE_LISTS.md) can be
linear even for a partial reduction on expanding binary matroids.

The [reciprocal pair construction](RECIPROCAL_PRICES.md) reduces
the price problem to one interval per mutual first choice. Here
is a refinement. A vertex outside those pairs can help communicate
prices **even when its own assigned number is never used as a
price**. No compatibility with its weight is needed for that job.

## A sufficient condition for arbitrary matroids

Take the true winner-to-loser exchange graph, omitting isolated
vertices for the definitions. Write a(x) and b(y) for winner and
loser ranks in the strict order starting at one. For each loser y
write f(y) for its latest winner, for each winner x write g(x)
for its earliest loser. A root i is a loser with g(f(i)) = i.
The root intervals are the sets of integer gaps

    [a(f(i)), b(i)).

Send the basis and the output multiplicities of f and g in O(n)
bits. They specify the maps exactly by the
[extrema argument](RECIPROCAL_PRICES.md#the-groups).
Iteration of y ↦ g(f(y)) reaches a root R(y). On every exchange,

    a(x) ≤ a(f(R(y))) < b(R(y)) ≤ b(y).

Pick a set of gaps D meeting every root interval. An n-bit mask
suffices. Number the gaps in increasing order from zero and use
H = ⌈log₂ |D|⌉ bits per index. With no edges the task is empty.
Choose **any** index z(v) per vertex satisfying

* z(x) ≤ z(y) on every exchange x → y,
* for each root i, both indices z(f(i)), z(i) denote gaps in
  its interval.

For example, assign every winner the first gap at or after it and
every loser the last gap strictly before it. The displayed chain
guarantees existence and monotonicity. Alternatively, at nonroot
vertices (those outside the reciprocal pairs) only the first
condition matters. Indices there may even refer to gaps on the
wrong side of the label.

For each root select one endpoint. Demand j bits at that vertex,
where j is the length of the common prefix of the two indices,
possibly H. All other demands are zero. Use b bits under any fixed
public prefix code for the lengths given the roots. At depth d
keep all vertices and only edges with equal d-bit index prefixes.
Count components meeting a demand of at least d, giving c_d.
For these minimal demands the endpoint choice does not affect c_d
since the pair is still joined. Alternatively demand H bits from
one endpoint of every pair, at zero depth-description cost. Then
the endpoint choice **can** affect c_d.

**Result.** The extra price description cost beyond O(n) bits is
at most

    b + 2 Σ_{d=1}^H c_d.

Any input can choose either rule. In particular, a uniform O(n)
bound on this expression over all inputs on dual minors suffices
for exact expected linear comparisons. It suffices even to achieve
this for the graph incident to a fixed positive fraction of losers
in either polarity on every such instance, by the
[hidden fraction argument](RECIPROCAL_PRICES.md#a-hidden-fraction).
Use the restricted graph for both maps in that version. Compare
weights only, allowing arbitrary work on hypothetical orders.

**Proof.** Read the digits of z in base four. The first minimum
spanning forest for the potential differences is recoverable from
its unary degrees because the orientations are known and the
differences are nonnegative. Equal-index edges have cost zero,
which causes no problem among spanning forests. At every depth
within-prefix edges are strictly cheaper than crossing edges.
Therefore the [partial word code](../pivots/RELAY_FOREST.md)
applies. Send the endpoint mask and use the indicated demands.
For a pair with j < H in the first rule, take the greatest index
in the left child of its recovered prefix. It is at least the
winner index and strictly less than the loser index, hence valid
even if |D| is not a power of two. Otherwise use the decoded
index directly. In either rule the resulting gap q(i) lies
between the two offers.

Finally give each loser y the price q(R(y)) and each winner the
minimum of its neighbours' resulting prices. These are the actual
forecasts. The displayed chain proves the price inequalities on
every edge. Apply [price search](PRICE_CHAIN.md) by enumerating all
messages within the budget. This proves the claim.

## Dense edges can help even on an antichain of roots

Take m a power of two. Use 2m unit columns wᵢ,xᵢ and m additional
binary columns yᵢ supported on xᵢ and w₁ through wᵢ. Put all w
first, in any order, and then the pairs xᵢ,yᵢ in increasing i.
Every yᵢ loses, f(yᵢ)=xᵢ and g(xᵢ)=yᵢ. Every root interval is
a distinct singleton. The poset Q of RECIPROCAL_PRICES is an
antichain because xᵢ touches only yᵢ. Both the linear-extension
code and the weak-map code there charge Ω(m log m) bits.

Assign all three vertices of index i the gap after xᵢ. The w
vertices have no demand at all. Every nonempty prefix of indices
induces a connected graph since the least w in it touches every
y there, and each w and x touches its own y. Thus c_d = 2^d and
the sum is 2m−2. Deleting inactive vertices before counting would
leave m isolated requests at every depth. This separates the bills
for these witnesses. There are other ways to optimise this family.

The charge can still be large. For disjoint parallel pairs in
consecutive order with arbitrary permutation of the pairs, every
root gap is forced. Every pair pays at every bit. Direct sums
should of course be split before applying the criterion. Nothing
here proves that a favourable assignment always exists on connected
instances.

[Lean](../../LinearMatroid/RelayPrices.lean) checks the rounding
inequality and the conversion from intermediate offers to
simultaneous prices, using the [reciprocal walk](../../LinearMatroid/ReciprocalPrices.lean).
[RelayForest](../../LinearMatroid/RelayForest.lean) verifies the tree
code. Their application to the graph and the comparison reduction
are written arguments.

The [finite check](../../scripts/check_relay_prices.py) covers all
forward bipartite graphs on five ranked labels, every admissible
subset of the internal gaps and mixed endpoint and common-prefix
choices. It also verifies the component sum in ten dense examples.
