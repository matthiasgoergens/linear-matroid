# Carry degrees through changing exchange graphs

A single [forest](../prices/FOREST_LISTS.md) can describe a whole
hierarchy on one exchange graph. The [optimisation algorithm](FLOOD.md)
changes the matroid and the basis at each public split. A child
need not even lie in one of the parent's hidden blocks.

We can still reuse **the number of selected edges at each label**.
The edges themselves may all disappear. A useful way to generate
these numbers is to take another weight order consistent with the
final comparisons. Its disagreements with the true optimum supply
matching edges inside the hidden blocks, with a small correction.
We can choose several such orders in hindsight and pool their edges.

Write H = 1 + log* n and c = ceil(log₂(16H)). For any integer t ≥ 1
one prediction costs O(t n H c) expected comparisons. It has a public
error bound F. On each realised traversal, either

* F ≤ n/96, or
* the geometric error count exceeds n/1024, or **every** choice of
  t alternative completions needs more than tn additional forward
  edges in the test below.

The probability of geometric error above this threshold can be made
arbitrarily small by a fixed increase in the cutoff. There is also a
bound directly in expectation. If the expected minimum additional
edge count is O(tn) on each minor, increasing the absolute probe
constant to cover that bound gives exact expected O(t n H c)
comparisons. The hypothesis must hold for the resulting algorithm.
For fixed t this saves a logarithmic factor. I have no proof that
arbitrary matroids meet it.

## A decoder that never needs to know the matching

At a node of the prediction use the [closing blocks](SEAL.md) at
the actual local minimum basis G. Direct exchanges from winners
to outsiders. Every crossing goes from an earlier to a later block.
Give terminal components one last common date. The decoder knows
the local graph from G and knows the ordered triggers from the
usual header.

Select any multiset of internal edges. Give the decoder their
degrees, counting repetitions. The graph is bipartite with known
roles, so degrees specify both endpoint lists. Process closed
blocks in trigger order, removing earlier blocks. From the trigger

* go backwards along **every** remaining exchange,
* go forwards only along selected edges.

Require that every vertex of the block can be reached. No condition
is imposed on terminal vertices. A spanning tree always suffices.

**Pairing invariance.** Use any realisation of the degrees on the
whole graph. All its edges are internal. The sum of head minus tail
dates is fixed by degrees, zero in the original selection and a sum
of nonnegative terms in every realisation. Inside a block let S be
the vertices reached with the original selection. No graph edge
enters S, and no selected edge leaves S. Its total winner degree
equals its total outsider degree. Consequently no alternative
selection can leave S either. Interchanging the selections proves
equality. Even taking their union gives the same reach.

Equivalently, inside the block take the smallest set containing
the trigger, closed under predecessors, with equal degree sums on
the two shores. This is precisely the reached set. Thus for fixed
initial edges the least number of extra forward edges to reach
the block is a directed spanning tree cost. Reverse arcs and
initial forward arcs cost zero, other forward arcs cost one.
A traversal gives such a rooted tree by first discoveries, and
every such tree gives a traversal.

**Example.** Suppose one perfect matching is available inside a
balanced closed block. It works without additions exactly when
every proper subset S of its outsiders containing the trigger has
strictly more than |S| winner neighbours inside the block.
Indeed a stalled traversal has a proper reached outsider set with
exactly as many neighbours. Conversely a tight S uses up all its
neighbours in any perfect matching and traps the traversal. Only
sets containing the trigger matter. In particular the graph with
edges xᵢ → yᵢ and xᵢ → yᵢ₊₁ works from yₖ on k pairs, although its
unique matching alone has k components. No connectivity of the
union of perfect matchings is required.

## The public traversal

Follow [shared prices](../prices/SHARED_PRICES.md) at size m with
L = ceil(log₂ m), block cap L³ and anchors sampled independently at
rate 1/L. Use its three forecast rows per label and a single weighted
population across the recursion. A closed winner forecasts the
position of the last anchor through its trigger. An outsider uses
the two largest distinct neighbouring winner block numbers, including
a common terminal number. At least one gives the last earlier adjacent
block if such a block exists. Terminal and absent offers are blank.
A position of zero is a sentinel.

Use b+c probes per row with reward exponent b = 2^18 t c.
Whatever the records offered, choose the public basis and ordered
split with least crossing cover as in [SEAL §4](SEAL.md#4-choose-a-partition-we-can-actually-use).
Skip its triggers and recurse on the projected components. The
choice is always possible by allowing the full vertex cover.
Sort below the cutoff. The prediction is a basis. F is the sum of
public cover sizes plus public skips. It bounds missed winners on
**every** order consistent with the transcript.

For the hidden plan write R for the total unresolved forecasts of
the true records and T for geometric exceptions plus public skips.
Geometric exceptions include each closed winner after its block's
last anchor, including the whole winner side when there was none.
Each hidden crossing is certified unless its endpoints meet the
exceptions or unresolved rows. Therefore

    F ≤ R + T.

The standard geometric calculation gives E T ≤ n/2^20 by choosing
a sufficiently large absolute cutoff, and total nonleaf volume
at most 4Hn. The true plan at each node is fixed before its sample.

## A supply of internal edges from other completions

After observing the entire run take **any** t global orders extending
its comparisons, repetitions allowed. At each node let B₁,…,Bₜ be
their greedy answers on the actual public minor there. These need
not equal the restrictions of their root answers. For each Bᵢ take
a [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
from G minus Bᵢ to Bᵢ minus G using exchanges at G. Delete the
matching edges crossing hidden blocks.

Across the tree each matching loses at most R+T edges. A reversed
edge cannot have been certified. The exceptional endpoints cover
all such crossings and matching edges are disjoint within a node.
We may equally charge the actual number of losses if smaller.

Pool the remaining matchings. Let A be the sum over closed blocks
of the minimum **additional** forward edge count above. Use no
additions in terminal components. Minimise A over the completions
and matching choices if desired. The matching edges need never be
sent. Their degrees before deletion are simply the numbers of Bᵢ
that disagree with G at each label.

There is no dependence on a record's future success in defining this
test. Given the actual order and transcript, all true forecasts are
fixed by the closing plans and anchors. R may be defined by checking
which of these comparisons the transcript leaves unresolved.

## Cost of the hidden message

The population starts with t+1 masks costing (t+1)n bits. Inherit
them on the public children, patching each bit independently with
probability p = 2^(−c). For **each** of the t+1 orders the public
cover and skips bound the change between its parent answer and the
union of its true child answers. Their cardinalities agree, hence
there are at most 2F changed bits per order over the entire tree.

At a node compute the disagreement counts from the patched masks.
Use t deletion masks, one per matching, removing both endpoints
of each discarded edge. A one costs c bits, a zero at most 2p.
Give each added forward edge one unit at each endpoint, coding
an endpoint count j with mass (1−p)p^j. Use the resulting degrees
to run the decoder. Reject invalid decodings or give them blank
forecasts. Send trigger IDs, order and anchor positions in the usual
O(m/L²) header. The algorithm branches over all messages, never
receiving one as advice. Degree counts can be capped by node size
for additions. No future comparison is read by a decoder.

The total population grows by at most 1+p per forecast row. A true
branch gains a factor at least 2^b for each unresolved forecast.
Using p·4Hn ≤ n/4, the initial masks, header, zero factors and
population growth cost at most 32(t+1)n bits together. Thus

    bR ≤ 32(t+1)n + 2c(t+1)F + 2ct(R+T) + 2cA.

Since F ≤ R+T and b ≥ 16c(t+1), this gives

    bF ≤ 64(t+1)n + 4cA + 2bT.

This proves the traversal dichotomy. It also bounds expected
misses by a small fraction of n when E A ≤ Ctn and the reward
constant is sufficiently large in terms of C. Apply
[fresh prediction repair](../repair/PREDICT.md) on each minor with
the same parameters, using the original H as a ceiling. Alternatively
test F and fall back to [FLOOD](FLOOD.md) on failure. This last
variant adds O(n H c²) times the failure probability per attempt
to the prediction bill and always supplies the required accuracy.

## A test without any alternative orders

The very same probes can include a second population, sharing half
the initial mass. At each node choose arbitrary nonnegative integer
loads realisable by internal edges and passing the directed reach
test. Cap each at the original n. Let D be the sum of root loads
and all absolute changes at surviving labels on descent. This
includes no charge for a label disappearing. Then

    bF ≤ O(n + cD) + 2bT.

Indeed keep only G and its patches. Start the loads at zero and
code positive and negative increments separately by the geometric
rule. The total nonzero charge is cD and the defaults cost O(n).
An extra bit for choosing the population fits the earlier bound.
This handles graphs that change completely between visits so long
as the degree counts persist. For instance all-one loads work on
every balanced block satisfying the rooted neighbour test above,
provided terminal components also have perfect matchings or their
loads are separately adjusted. Singleton terminals may take zero.

The test still requires a cheap description along the *actual*
traversal. A new choice of the whole degree vector at every level
can have D of order nH. The interval where this approach improves
the general bound is D = o(n log₂(2H)), using t large enough to
pay for D/n but smaller than log₂(2H).

## Verification

[LoadReplay.lean](../../LinearMatroid/LoadReplay.lean) proves recovery,
invariance of closed sets under re-pairing, pooling, the disjoint
cover count with supplied charges and the final arithmetic. The
matching construction, probability analysis and recursive application
are written proofs.

Run `python3 -B scripts/check_load_replay.py`. On all bipartite
graphs with three labels per side it checks 59,049 rooted replays,
including 1,457 degree vectors with nonunique realisations, and
1,152 rooted perfect matching tests. Exactly 576 pass the strict
neighbour test. These checks concern the graph decoder only.

[Testing every completion at once](CUT_REPLAY.md) replaces degree lists with scores of bounded total variation.

The Lean lemma `invariantRemaining` extends the reached set by the removed prefix before re-pairing edges, as suggested in the [mythos review](https://github.com/matthiasgoergens/linear-matroid/blob/333cbea/FOR_CODEX.md#review-of-load_replay-and-loadreplaylean-28-december-main-7e3bbc1).
