# Nominate or describe a smaller forest

**[Recover hidden blocks from earlier probes](FLOOD.md).** On
arbitrary matroids the expected comparison bound is now
O(n H log₂²(2H)), H = 1 + log* n. Each successful probe helps
decode the next pass. Only exceptions need extra edges in the
message. This is a written proof with partial Lean verification.

**Theorem (written proof).** Put H = 1 + log* n using binary
logarithms. Every matroid admits exact minimum basis optimisation
on every input order in expected

    O(n H² log₂(2 + log₂ H) / log₂(2H))

weight comparisons. This is o(n H²), improving the [closing
bound](SEAL.md). It still falls short of linear comparisons.
Use public tie breaks. All unweighted computation is free, including
enumeration of bases, graphs, comparison completions and codes.
The saving is asymptotic and the constants are large.

The new step is a dichotomy. If many vertices of the hidden blocks
have low internal degree, try [nominations](../certificates/NOMINATION.md). Otherwise
we can transmit a connected dominating set of each block, instead of
the entire spanning tree. The decoder reconstructs the membership
of the remaining winners by looking at an adjacent outsider. We can
tell which algorithm to run **without seeing the blocks**.

## 1. The two searches have different purposes

Use the adaptive prediction tree of [shared prices](../prices/SHARED_PRICES.md).
At a call on m labels put L = ⌈log₂ m⌉ and a = L³. Take an integer
d ≥ 2, fixed for the entire prediction. Stop by sorting below a
large absolute cutoff or when L ≤ d. On each other call consider
the hidden [closing construction](SEAL.md#1-describe-the-hidden-partition)
at the true optimum G with threshold a.

Recall its properties. Exchanges go from winner to outsider.
Start with all winners present, insert outsiders from cheapest to
dearest with their incident edges to present winners, and remove
the component just formed if its size exceeds a. Its last outsider
is its trigger. Other final components are terminal. The closed
blocks are connected. Removing their triggers leaves components
of size at most a. A crossing edge goes forward in block order and
its endpoints straddle the earlier block's trigger. Put all terminal
blocks last. There are at most m/(a+1) triggers.

* First, always run a **fresh** [full price search](SEAL.md#3-prices-pay-only-for-crossing-edges)
  at this call. Its purpose is to find a profitable nomination.
  If successful, force the nominees and continue on one smaller minor.
* On failure, run a **shared** sparse price search with the short
  code below. Only this second search pays for splitting into child
  problems. We keep its record weights across all recursive calls,
  including the calls that use nominations instead.

The first search uses all forest degrees and a trigger mask. The
threshold a ≥ L still allows the 7m-bit menu in SEAL, since the
number of triggers only decreased. The second search uses only
the basis mask and a compressed description of winner block numbers.

## 2. Test for cheap nominations

Put B = 2048^d. Spend O(mdB) comparisons on the full search with
parameter ⌈21·8192dB⌉. The transcript certifies every true crossing
edge except those incident to a hidden set of size at most

    m/(8192dB).

This is a deterministic guarantee from the insertion tree and the
two row probes. The endpoint statement only needs price inequalities
on the crossings.

Search in both polarities for a basis A, an exceptional set Z at
most that large, and at least m/(2d) rows in A outside Z satisfying
the following test. Each row has at most d exchangeable outsiders
outside Z that are **not certified dearer**. Duality reverses the
order and transposes exchanges. This test uses the transcript alone.

If at least 2m/d vertices of the true closed blocks have internal
degree less than d, one side has at least m/d such vertices.
Discarding the exceptions leaves enough rows at the true basis in
that polarity. Hence **failure implies fewer than 2m/d vertices
of low internal degree in closed blocks**. No condition is imposed
on terminal blocks.

On success use the basis and rows actually found. Initially suspend
the outsiders in Z. In rounds 0 through d find each designated row's
cheapest unsuspended member, including the basis member, by one
[set minima batch](../../THEORY.md#verification-and-sampling). Suspend all
newly nominated outsiders. Write hᵢ for the number already suspended
and wᵢ for the distinct nominees in that round. Every designated
row nominates itself by the last round and continues doing so.
Put z = max(0, maxᵢ(wᵢ−1024hᵢ)). Then

    hᵢ₊₁ ≤ hᵢ + wᵢ,
    m/(2d) ≤ w_d ≤ B (1024h₀ + z),
    z ≥ m/(4dB).

Indeed 1024hᵢ+z grows by a factor at most 1025 per round, and
1024Bh₀ ≤ m/(8d). The batch cost is O(md) in expectation.

In the best round predict its w distinct nominees as winners in
the working polarity. They all win after deleting the h suspended
outsiders. Each is cheapest outside the hyperplane spanned by the
other basis members, among unsuspended labels. They are independent,
and at most h fail to win in the original problem since adding h
competitors can replace at most h winners. Contract them and recurse,
or delete in the original orientation if working in the dual. Lift
the prediction by the fixed decisions. Keep all child masks in the
original orientation.

This adds at most h misses to the child misses. In the contraction
polarity the true child optimum is contained in the old winners
outside the fixed set, by diminishing returns. Complementing preserves
distance between equal-sized predictions. It also costs at most 2h
changes to update the old true mask on the surviving labels. These
are the [noisy contraction](../certificates/NOISY.md) inequalities. Across the tree

    Σ successful h ≤ n/1024,       Σ successful m ≤ 4dBn,

since w ≥ 1024h and w ≥ m/(4dB), and the w labels leave permanently.

## 3. A short code when the test fails

Here the basis G is given to the decoder. Consider just the disjoint
union of the internal graphs of closed blocks. The decoder does not
know this graph. It knows the whole fundamental graph, including
crossings. We show that winner block numbers, with one terminal
symbol, cost

    O(m log₂(2d)/d + m/L²) bits.

Sample a public mask of all m vertices at rate p = ln(d)/d,
then keep just the sampled vertices in closed blocks. Call these S.
The following estimates refer to the hidden internal graph.

* The whole mask has expected size pm.
* The expected number of closed vertices with no neighbour in S
  is at most 3m/d. Each vertex of degree at least d has probability
  at most exp(−pd) = 1/d of being missed. Count all low-degree
  vertices against the other 2m/d.
* The graph induced by S has at most 3m/d components in expectation.
  Give all labels a uniform random auxiliary order. The first
  vertex of each component is first among the sampled vertices
  in its closed neighbourhood. For degree j the probability of
  that event, including being sampled, is at most 1/(j+1) by
  symmetry. Again charge low degrees separately.

With probability at least 1/2 all three quantities are within a
fixed constant times their stated bounds, by Markov and a union
bound. There is a public list of O(m²) masks hitting every possible
internal graph and choice of closed vertices satisfying the degree
condition. Indeed there are at most 2^(m²+m) such choices, so take
more than m²+m independent trials. Find a good list by exhaustive
search. The random auxiliary order was only used in the estimate.
Neither this list nor the sampling argument costs weight comparisons.

Choose a successful mask. Add one internal neighbour for each missed
vertex. Closed blocks have no isolates. Now every vertex, including
every selected one, has an internal selected neighbour. The number
of selected components is still O(m/d). Connect them within each
block by adding O(m/d) more vertices in total. To see this, assign
each vertex to a selected component at distance at most one, keeping
selected vertices in their own components. Each edge between regions
gives a path of length at most three between their components.
The region graph is connected in each block. Use a spanning tree,
adding at most two vertices per tree edge.

Send the mask index, one closed-membership bit per mask vertex and
the subset of extra vertices. The latter costs O(m log₂(2d)/d)
bits by the binomial bound on subsets of size O(m/d), using the
full mask for bounded d if cheaper. Send the degrees of an internal
spanning tree per closed block on the selected vertices, in unary
with terminators, using O(m log₂(2d)/d) bits. All counts can be
padded to public bounds. The log m overhead fits the displayed cost.

Decode **any forest of those degrees** in the known graph on selected
vertices. At each block prefix the sum of winner degrees minus the
sum of outsider degrees is zero. Every crossing has the same sign,
so none crosses. The fixed edge count forces one tree per block.
This is the [forest lemma](SEAL.md#2-send-the-partition-in-linear-bits-without-its-order)
on a smaller ground set. Name the order of these trees with at most
O(mL/(a+1)) bits. For each winner take the earliest adjacent selected
outsider's block or the terminal symbol if none exists. An internal
neighbour attains the correct number and a crossing can only point
later. Terminal winners cannot meet a selected outsider. This
completes the decoding.

## 4. Charge the shared price probes

At failed calls use [shared prices §§1–3](../prices/SHARED_PRICES.md#1-sparse-anchors)
with the preceding code. To recall the mechanism, independently
sample anchors at rate 1/L and sort them. Send the count of anchors
through each hidden trigger for O(m/L²) additional bits. A winner
forecasts the anchor at its own block count. An outsider forecasts
the two largest distinct neighbouring block indices, including
the terminal symbol in the ranking. Use blanks for missing or
terminal entries. The last crossing block is among those two if
there is a crossing. For a crossing the two probes certify the edge
by transitivity unless a probe is unresolved or the earlier winner
lies in the unsampled run ending at its trigger. The expected number
of such geometric exceptions is at most m/L², conditional on entry.
Choose the hidden plan before sampling the anchors.

Search for a candidate split with minimum crossing cover by
[SEAL §4](SEAL.md#4-choose-a-partition-we-can-actually-use). Its
cover is at most the number of unresolved true forecasts plus
geometric exceptions at this call. Skip its triggers and recurse
on its components. By the [improving cut lemma](../exchanges/IMPROVING_CUTS.md)
its cover plus the skipped count bounds the local misses if the
children are solved exactly, and twice this bounds the changes
of true mask on descent. Child predictions need only be rank-sized.

Write V for total nonterminal volume, R for unresolved true rows,
J for changes of true mask and T for the geometric exceptions plus
candidate trigger counts plus the successful nomination charges h.
Then

    J ≤ 2(R+T),       final misses ≤ R+T.

On each path there are O(H) failed tests because two applications
of m ↦ ⌈log₂ m⌉³ reduce sufficiently large m to at most log₂ m.
Intervening successes decrease size. Therefore failed volume is
O(nH), and Σ_failed m/L² is at most n/2048 by raising the absolute
cutoff, since successive L values at least halve. So E T ≤ 2n/1024.
In particular these estimates never charge a new forest at a
successful nomination.

Set d = max(2,⌊log₂(H)/64⌋), so dB = O(H) and V = O(nH).
Take c = ⌈log₂(2H)⌉. Start with uniform basis masks (all bit strings).
Branch on the sparse descriptions only at failed tests. At **every**
descent, including a nomination, flip each surviving mask bit with
probability 2^(−c) in the population of records. Use b+c weighted
median comparisons per row and reward surviving records with 2^b
extra copies. As in shared prices, the total mass grows by at most
1+2^(−c) per row. For the record tracking true bases throughout,

    bR ≤ F + cJ,
    F = O(n + nH log₂(2d)/d + 2^(−c)V).

The first term pays for the initial mask and anchor counts, the
second for all short codes, and the last for mass growth and unchanged
bits. The full preliminary searches leave the population untouched.
The adaptive traversal retains all earlier mass updates. Choose
b ≥ 4c sufficiently large of order c + H log₂(2d)/d that
1024F ≤ bn on every traversal. Absorbing the changes gives

    E misses ≤ 2F_max/b + 2 E T ≤ n/96.

## 5. Cost and formal scope

Preliminary searches and nominations cost O(nH dB) in expectation.
Leaves cost O(n(1+d)). Sparse probes and anchor sorts cost O(nH b).
Since dB = O((1+log₂ H) H^(11/64)), these fit the stated comparison
bound. [Prediction repair](../repair/PREDICT.md) now gives exact optimisation
by a geometric sum with fresh predictions on all minor calls. One
may keep H fixed at the original value for all these predictions.

[DenseSeal.lean](../../LinearMatroid/DenseSeal.lean) checks the nomination
growth, profit, neighbourhood symmetry count given disjoint equal
counts, decoding from neighbours, connector arithmetic, successful
volume charge and total loss inequality. It uses the existing
[shared price](../../LinearMatroid/SharedPrices.lean) and
[forest](../../LinearMatroid/Seal.lean) developments. The full algorithm,
probability argument and asymptotic estimates are written proofs.

[The decoder test](../../scripts/check_dense_seal.py) constructs 3,000 small
bipartite graphs with ordered connected blocks, crosses only in
the forward direction, and optional terminal vertices. It tries all
decoding forests of the transmitted degrees on the selected set.
All 3,167 forests recovered the correct winner numbers and passed
the two-price check. In 2,589 graphs some closed vertices were
omitted. This tests decoding, not the comparison complexity.
