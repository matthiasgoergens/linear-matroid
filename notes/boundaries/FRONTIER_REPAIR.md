# Exact optimisation from one bound on simultaneous parallel pairs

[Paired delays](../packets/PAIRED_DELAY.md) pay for unresolved keys by disagreement on one shared sample and improve the exponent for imperfect one-sided cutoffs.

[Frontier cubes](../adaptive-tests/FRONTIER_CUBES.md) show that a linear budget needs unboundedly many batches to force bounded K.

[Swap repair](SWAP_REPAIR.md) also uses the number of sensitive adjacent swaps to reduce the cost when K is large.

Let P be a known partial order of cheap-first comparisons on n elements.
Let K be the largest number of parallel pairs in direct sum that can
be exposed **at one frontier**. Contract a P-ideal and restrict to any
subset of the minimal remaining elements. Require the resulting matroid
to consist of those pairs. Count weight comparisons only.

**Theorem (written proof).** On every extension of P, an exact Las Vegas
minimum basis costs expected

    O(n log₂(2+K))

additional comparisons. In particular a bound on K on **one transcript**
suffices for linear comparisons. There is no hypothesis on arbitrary
minors. Structural work can be exponential.

The [previous prediction bound](SWAP_PIVOTS.md) paid for the order of
a list of pivots using K. To get exact recovery we avoid creating
new opportunities for pairs by arbitrary contractions. We move
elements to the latest legal positions, then sample whole groups.
A buffered search keeps the recursion affordable even when the groups
become large.

An expected linear preparation giving bounded E log₂(2+K) on the
original input would suffice for the general conjecture. Finding one
remains open. With empty P this parameter is the largest direct sum
of parallel pairs obtainable as a minor. With comparisons it can be
much smaller. Ordering independent parallel pairs as blocks leaves
K = 1, irrespective of their number.

## 1. The recursive objects

Keep V elements in u nonempty packets. Each packet has one key and
a fixed internal order. The order on elements includes the internal
chains and all comparisons implied by a poset P on keys. We need the
basis for the true concatenation. Count K on the **element** order.
Initially each element is its own key.

Strengthening the element order cannot increase K. Restricting to
an ideal cannot increase it either, since every frontier witness in
the restriction lifts unchanged. Reversing and dualising preserves
K. For frontier U after I take the complementary prefix outside
I ∪ U in reverse. The resulting minor is dual and parallel pairs in
direct sum are self-dual.

Split each packet into consecutive pieces of at most d = ceil(V/u)
elements. There are N ≤ 2u keys now, inheriting all comparisons and
internal piece order. One piece comparison takes at most one original
comparison. Freeze this P until the final recovery step.

## 2. Which orders realise a given basis?

For each basis B attained on some P-extension form Z by adding all
fundamental arcs from the packet of a winner to the packet of its
exchangeable outsider, ignoring loops, then taking transitive closure.
Exactly the extensions of Z give B. Indeed all within-packet exchanges
are already oriented correctly. Here we use **all** the relations
of Z, even ones between packets playing the same role.

Let Q strengthen P by comparisons made so far. Suppose C meets all
arcs of Z absent from Q, and W is the complement of C. Then every
extension of Q restricted to W lifts to a Z-extension, by imposing
that chain and topologically sorting. The lift need not respect Q
on C.

In particular **C and the counts of B on C determine B** given Q.
Take any public W order extending Q on W. Two candidate bases with
those counts can each be realised in some interleaving with this same
W order. The first basis dominates the second in winner count on
every W prefix, since the corresponding full prefix is tight and C
counts agree. Reverse the roles to get equality. All packet counts
now agree. Both bases must minimise the same public internal tie
cost among bases with these counts. Indeed give packets distinct
integer costs in each realising order and add the same tiny internal
perturbation. Packet costs cancel in either comparison, and the
strict greedy optimum is unique.

## 3. Short prices for all remaining arcs

Let F = Z minus Q. If |C| ≤ m, use the pivot procedure on F.
Choose the earliest remaining target in the true order and remove
all sources strictly below it in Z. Repeat. For the true B these
are valid prices as in [swap pivots](SWAP_PIVOTS.md). A key can
be a source and a target, so give it two prices, one in each role.
Every chosen pivot has a distinct source witnessing its selection,
and targets are distinct. Consequently there are at most 2m pivots.

The backward decoder still has at most K choices. For each private
target take a witnessing F arc. Its source is strictly below
no other private target in Z. A source cannot equal another private
target, since transitivity would give the forbidden cross relation.
Work on the element order obtained by adding the fundamental arcs
of B to the original element comparisons. A packet path in Z need
not give a path between specified elements. To handle this, take
a generating path of packet arcs from the private source to the
target. Some step is absent from P and is a projected fundamental
exchange. Choose such a step and its element exchange. Its endpoints
are incomparable in the original element order. Inside that element
interval take a missing cover as in the swap proof. A cross relation
between chosen covers would project to a weak packet path and give
a forbidden cross relation between the original private endpoints.
The common frontier lemma therefore supplies that many parallel pairs.

Thus, for the true basis with such a cover, a public menu can describe
the prices in

    O(m log₂(2Nd(2+K)/m)) bits,                      1 ≤ m ≤ N.

Send C by a sparse mask, then its counts in [0,d]. Reconstruct B by
section 2. Send the pivot set and its set of true positions by sparse
masks, and decode the order backwards. For every source use the gap
immediately before its removing pivot, and for every target the largest
source price of its incoming F arcs. Give isolated roles dummy prices.
All masks of size at most 2m cost O(m log₂(2N/m)) bits. Reject invalid
records. No message is supplied to the algorithm.

## 4. Shrinking the hidden cover

Start with m = N. While m > u/(2²⁰ d), use the preceding menu and
the [buffered price search](BUFFERED_PRICES.md) to certify all F arcs
apart from a cover of size at most floor(m/2), for every true record.
Use separate adjacent copies for the two roles, doubling gap numbers
as in [reserve prices](../batches/RESERVE_PRICES.md). Project the
exceptional copies back to keys. Enlarge Q by the new comparisons,
halve m rounding down, and rebuild the menu. The **actual B** always
survives. We never need to identify it. If m reaches zero, section 2
already gives the answer.

There are O(log₂(2d)) passes, each costing
O(N log₂(2d(2+K))) comparisons because N/m ≤ 2²¹ d whenever a
pass starts. At the end choose any P-attainable B and cover C of
Z minus Q meeting the budget by unweighted search. The choice can
differ from the actual basis. The total number c of elements in C
is at most u/2²⁰.

## 5. A monotone error on the remaining keys

Use W as in section 2. For an ideal I of Q restricted to W put

    h(I) = r(↓ₚ I) − |B ∩ I|,

interpreting sets of keys as unions of packets in ranks and counts.
Here ↓ₚ includes the keys themselves. In particular only the
prerequisites in **P** are added. This is submodular by preservation
of unions, inclusion for intersections and rank monotonicity.

**It is nondecreasing.** Consider a legal step I to I+x in W. Choose
a W extension taking that step and lift it to an order giving B.
Now put every C key as late as P allows in the same W order, just
before its first W successor or at the end. Break ties topologically.
This is a legal P-extension. Immediately after each W prefix J the
set scanned is precisely ↓ₚ J (before any trailing C keys). Within
packet x every member of B still wins, since its predecessor set
only shrank. So the rank gain from I to I+x pays for the B count
of x, even before counting new C elements. This proves monotonicity.
We have h(∅)=0 and h(W) ≤ r(E)−|B ∩ W| ≤ c.

Apply this argument to the actual W order. Every true winner in
packet x also wins in the late scan by the same inclusion. Hence
a zero increment of h certifies that **no element outside B in x
is a true winner**. Reverse and dualise with the same C and the
complementary basis to certify winners. The reference order becomes
Z reversed. Only packets having a positive increment on at least
one side remain uncertain, at most 2c packets besides C.

## 6. Computing the sparse increments without leaving the promise

Extend h to subsets of W by first taking downclosure in Q restricted
to W. The result H is monotone submodular by the same union and
intersection argument, now using monotonicity of h. Its true increments
are unchanged. Use the [positive support filter](../batches/DROP_MERGE.md#filtering)
at rate p = 1/256. Solve on a Bernoulli sample S, then on the keys
with positive marginal over their earlier sample prefix. The latter
set contains all true positive jumps. Its expected size is at most
c/p by deferred decisions. Finding it costs expected O(N) comparisons
by one batch of set maxima on the least tight spanning witnesses.
This works for the integer H even if a jump exceeds one.

Here is how to implement either restricted solve on keys A ⊆ W.
Let L be P strengthened by all Q comparisons **within W** and closed
transitively. The L-downclosure of a subset of W equals the
P-downclosure of its Q-within-W downclosure. This follows by
collapsing P paths between W keys into Q comparisons. Assign every
key in ↓ₗ A to its earliest weak L-successor in A by batched set
minima. Every member of A owns itself. If i precedes j in L, its
owner is no later than the owner of j, by inclusion of successor sets.
Infer these comparisons between owners from the minima for free. Group by owner, using a
public L-extension within each group and preserving internal orders.
This only strengthens the element order on an ideal. The recursive
call on |A| keys therefore has frontier parameter at most K.

Through every A prefix the scan has processed exactly its L-downclosure.
Sum the returned basis counts by owner and subtract the B counts of
the W keys assigned to that owner. This gives the increments of H
on A. Empty calls need no comparisons. The dual pass works identically.

## 7. Finish and account

Keep C and the positive packets from either side. All other packets
now have certified bits. Record every comparison outcome at the current piece-key
interface during the two solves, including cached replies. Use
only actual piece comparisons here. Internal tie breaks in synthetic
child packets do not assert comparisons between the original keys. Every compatible completion has the certified bits by
replay. Move the certified packets as late as possible relative to
the remaining keys in this strengthened order, using the same owner
construction and omitting the trailing packets. The new order with
its trailing packets is a compatible completion. Its active decisions
agree with the true ones, since the active order is unchanged and
both bases have the same prescribed bits elsewhere. Equivalently
both optimise the same minor fixing those bits. Use one last grouped
solve on at most 3c keys, and restore the certified bits.

All five children have at most V elements apiece. Their expected
total key count is at most

    2pN + 2c/p + 3c ≤ u/32.

The preparation and all filters outside recursive calls cost expected
O(u log₂(2d) log₂(2d(2+K))), hence O(√(uV) log₂(2+K)). Set extrema
on at most N keys with at most O(N) queries fit this bill. By Cauchy
and Jensen the expected sum of child charges √(keys · elements) is
at most √(5/32) times the parent charge. These bounds are conditional
on each input. The sample solve can be large on a rare draw. For
rigour, first prove correctness of every finite returning execution
by induction. Then count calls actually entered, indexed by paths in
the five-child tree. Conditional on entry, pre-draw both samples.
Bound entered sample and survivor calls by the mathematical sample
and survivor sizes for the exact answers, counting a call never
entered as zero. The last call depends on prior transcripts, but
the bound 3c holds whenever it is entered. Thus the contraction
applies to entered calls without assuming termination. Sum the
expected charges by depth. Every nonempty call has charge at least
one, so the tree is finite almost surely. The initial charge is n.

## Checks and scope

[Lean](../../LinearMatroid/FrontierRepair.lean) checks the packet
rank inequality using the two prefix inclusions, its error charge,
mutual prefix dominance, the owner prefix test and the key budget.
[Buffered prices](../../LinearMatroid/BufferedPrices.lean) checks
the separator count, one mass update and the final comparisons.
[Swap pivots](../../LinearMatroid/SwapPivots.lean) covers the
underlying common frontier lemma. The complete algorithm and its
expected cost above are written proofs.

[Small binary tests](../../scripts/check_pivot_repair.py) enumerate
all packet orders, covers, reference bases and owner subsets on
300 random instances with two through six keys. They test count
uniqueness, monotonicity, zero increments and the grouped rank
calculation, including reference bases infeasible under Q. They
do not simulate the search population or recursive algorithm.
