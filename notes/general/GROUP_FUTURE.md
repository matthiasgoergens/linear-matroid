# One count per key for a whole adaptive traversal

[Square-root repair](../repair/ROOT_REPAIR.md) matches the ordinary rate at
linear total count error. [Combined passes](../repair/HYBRID_PASSES.md)
give O(n H log₂(2H+k/n) log₂(2+k/n)) expected comparisons on n keys
with count error k and H = 1 + log* n.

[Iterating count repair](../repair/PRICE_ROUNDS.md) gives exact expected
O(n + k H log₂²(2H)) comparisons and a separate bound of n H^(1+o(1))
for k ≤ n H^c with any fixed c ≥ 0, H = 1 + log* n.

A key can occur in several matroids. Take their direct sum, tagging the
copies. Compare keys in a hidden strict order and break ties within a
key publicly. Let m ≥ 1 count keys, M bound occurrences per key and
H = 1 + log* m (binary).

**Theorem (written proof).** For each fixed δ > 0 we can deterministically
return a basis with at most δMm wrong occurrence bits relative to greedy in

    O_δ(m H log₂(2HM))

key comparisons. This saves a factor log₂(2H) over the tower bound in
[grouped prediction](../cuts/GROUP_PORTAL.md). With V occurrences, split
each key into consecutive pieces of size at most ⌈V/m⌉. Their relative
order within a key is free. There are at most 2m pieces, so replacing δ
by δ/4 gives δV wrong bits in O_δ(m H log₂(2HV/m)) comparisons.

The issue in extending [future splits](FUTURE_TREES.md) is that one bad
key can change M bits, possibly at M *other* keys. Patching the guessed
answer after each recursive step would be expensive. Instead guess the
entire tree the algorithm will choose. For this tree **one total per key
determines every local optimum**, even when the minors on a path have
very different answers. We pay for this guess once. All searches over
unweighted objects below are free and can be enormous.

## 1. Which trees count?

At a node on u keys above a fixed large cutoff set L = ⌈log₂ u⌉ and
a = L³. At a basis draw each feasible exchange from winner to loser,
identify occurrences of a key and ignore loops. Use weak components.
These components are intrinsic. A bipartition has no crossing exactly
when both sides are saturated by the basis, equivalently their ranks
sum to the total rank. Indeed a deficient side has an outside-of-basis
occurrence whose fundamental circuit meets the other side's basis.

A split lists disjoint closed blocks in order, each with one trigger
key, followed by the remainder. The slice on a part contracts all
earlier parts and restricts to this part. Require each closed slice
to be connected with more than a keys. Delete its trigger **even if
rank drops**. The resulting components and the remainder's slice
components must all have size at most a. These nonempty components
are the children, visited in a fixed order. At cutoff there is one
tree. Else choose any legal split and independently any child trees.

Lift child bases by union, adding in each closed slice the canonical
trigger winners obtained by processing its occurrences in public order
after the rest. Any basis of the rest spans it, so those winners are
fixed. The result is a basis saturating every part prefix and also each
prefix ending just before a trigger. Exchanges can only cross forward.
Within a slice the graph is induced from the parent. Earlier basis
elements span the earlier parts and later ones are independent over
the whole prefix, so contracting the external basis gives exactly the
slice on restriction. The same reasoning applies before each trigger
and to direct summands. Hence all descendant graphs are induced from
the lifted root graph. Choosing greedy leaf orders makes the lift
greedy for their concatenation with each trigger last in its block.

For the **hidden** split use the true local greedy basis. Insert keys
in true order with all incident arcs to currently present keys. Remove
the component of the new key whenever its size exceeds a, marking
that key as trigger. Arcs go strictly forward in key order. At removal
there are no arcs to other present keys. Thus crossings go forward in
part order and end strictly later in key order than their source
block's trigger. No incoming exchanges implies saturation of each part
prefix, and the same holds just before its trigger. The projection
argument above applies, with the true canonical trigger bits. Removing
the trigger leaves the old components of size at most a. This proves
legality and existence.

## 2. Two descriptions paid once

Put c = ⌈log₂(16H(M+1))⌉. As in [the size estimates](FUTURE_TREES.md#2-count-without-paying-for-every-level),
depth is at most 4H, since L at least halves and two descents reduce
size to at most log₂ u above a sufficiently large cutoff. Nonleaf
volume is at most 4Hm. Summing along each key path gives ∑ u/L² ≤ m
and ∑ u/L³ ≤ ηm for any fixed η > 0 by raising the cutoff. In
particular even a *different* split at every visited node has at most
ηm triggers altogether. There are at most 2m nonleaves since unary
nodes retire a key and the leaves are disjoint.

**Public tree.** Write C(N) for the count of legal trees on a node N,
P(N) = ⌊log₂ C(N)⌋. Then P(root) = O(cm). Send the greedy lift from
fixed leaf orders using m counts in [0,M]. These determine its basis
by the argument below. Extend leaf spanning forests bottom up to one
tree per closed block and per final component, keeping all child edges.
At each key send **separate outgoing and incoming lists** of depths
where incident edges were added. Send lengths in unary and each depth
in c bits. This costs O(cm) since the root forest has fewer than m
edges. Send the ordered trigger IDs with a count per nonleaf using
O(u/L²) bits there, since there are at most u/(a+1) triggers.

At depth j retain entries of depth ≥ j on this node. Realise these
directed degrees by any forest in its induced graph. The net outflow
of every true part prefix is zero, and all crossing arcs go forward,
so no such edge occurs. Within the remainder distinct components
cannot communicate. The edge count forces each part other than the
remainder and each final component to be spanned. Thus the decoder
recovers the parts and the ordered trigger list identifies the split.
This gives a uniquely decodable tree description.

**Local optima.** For a proposed tree take the direct sum of *all
nonleaf calls*, tagging occurrences by node. Each key occurs at most
4HM times. Send one count of its total wins, costing O(cm) bits over
all keys. To decode, among tuples of bases with these totals minimise
the sum of public tie indices. To see uniqueness for the true totals,
give each occurrence the cost of its key position times a sufficiently
large integer plus a distinct public index respecting local ties.
Each local greedy basis uniquely minimises local cost. The primary sum
is fixed by the totals. Thus the tuple of true answers is the unique
tie minimiser. No knowledge of key positions is needed to decode.

**Refinement.** In the comparison bound one can use instead

    c = ⌈log₂(16H) + (1/m) ∑ₓ log₂(1+Dₓ)⌉,

where Dₓ ≤ M counts the maximum number of strict decreases of the rank
marginal of group x along a chain of subsets avoiding x. Use the
[drop code](../batches/DROP_CODE.md) for both descriptions of counts.
Every node contracts and deletes whole groups, so chains lift by adding
the contracted groups. A strict decrease in a sum of nonincreasing
marginals requires a decrease in some summand. Thus the direct sum
has at most 4H Dₓ drops for x, giving at most ∏ₓ(1+4H Dₓ) possible
vectors. The depth fields still fit. M continues to bound damage.

## 3. Predicting while choosing the tree

Start one population of total mass one. Give equal mass to every
possible public tree, then equal conditional mass to each possible
aggregate vector on it. Enumerating all orders suffices. When a public
choice disagrees with a proposed tree discard the record without
rescaling. Keep weights across siblings. For **every** eventual public
traversal its tree and true vector were present from the start. This
costs at most P(root)+O(cm) bits of negative log mass, regardless of
which guesses influenced the comparisons.

At each visited nonleaf independently branch every record on a proposed
hidden split S. Put

    v(S) = ∑ P(child),     d(S) = P(node) − v(S).

Use mass fraction 2^(−1−d(S)). These fractions sum to at most one
by C(node) = ∑ₛ ∏ C(child). Discard incompatible proposals, requiring
that the guessed basis be a lift for S with forward crossings and
the trigger order conditions of Section 1 in some compatible local
greedy order. The actual record always survives. Public and hidden
splits need never coincide.

Use a sorted chain inherited by restriction, initially empty, and
the [two forecasts per key](../cuts/GROUP_PORTAL.md) with b = 2A,
A = Kc for a large fixed integer K. Each record puts cuts immediately
**before** its ordered triggers. Send initial inherited gaps in L+1
bits per cut. For a nontrigger key forecast its own block cut if
closed and the last source cut among incoming crossings if any.
In the true record the key precedes the first requested trigger and
follows the second whenever requested.

* Process each nonchain key once. Sweep gaps with the combined mass
  of both requests, marking and resetting whenever accumulated mass
  exceeds 2^(−b−c) times current population mass. Binary search the
  O(2^(b+c)) marks for the actual gap by comparing with chain neighbours.
  Insert on a hit. On a miss multiply by 1+2^b the weight of each
  record with either request in the same unmarked run as the actual
  gap. Growth is at most 1+2^(−c).
* On insertion branch on how the ordered cuts split in its gap,
  putting an inserted trigger's cut to its left. The
  [online code](../prices/ONLINE_MERGE.md#the-coding-lemma) costs
  at most six bits per insertion plus twice the cut count. Each key
  enters the inherited chain at most once over the tree.
* On the final chain for each omitted key request the last chain
  key strictly before its own trigger and the first at or after the
  incoming trigger, using blanks when absent. For each row make b+c
  [weighted median probes](../prices/CHAIN_PROBE.md#the-row-lemma).
  Multiply surviving unresolved forecasts by 1+2^b. Again growth is
  at most 1+2^(−c) per row.

Charge an exception once per true nontrigger visit if either requested
gap equalled the actual gap on a miss or a requested comparison remained
unresolved. Each exception earns at least b bits. Otherwise unequal
gaps supply separating chain witnesses which persist through further
insertions. Chain members witness themselves. For every crossing x → y
between unexceptional nontriggers, x's witness is strictly before its
trigger and y's at or after that trigger. The chain certifies x < y.

## 4. Pay for mistakes

For each legal split minimise over lifted bases the size of a key
cover of crossings uncertified in the forward direction. Add the
trigger count to obtain e(S). Choose the public split U minimising
v(U)+A e(U). Recurse and lift, sorting leaves. By
[improving cuts](../exchanges/IMPROVING_CUTS.md) the true slice optima
miss at most M times the cover size in parent winners. Forcing a
trigger last loses at most M further winners per trigger since
moving it later can only help the other occurrences. Lifting adds
fixed trigger bits. Thus for F = ∑ e(U) we miss at most MF winners,
or 2MF wrong bits.

The hidden split has e(S) ≤ i+2s for i exceptions and s triggers,
since all triggers may also be in the cover. Write X = ∑ d(S),
R = ∑ i, T = ∑ s and P = P(root). Public drops telescope, giving

    X + A F ≤ P + A(R+2T).

Follow the actual tree, aggregate vector, hidden splits and gap
messages retrospectively. Splits cost X plus one bit per nonleaf.
Initial gaps and insertion messages cost O(m) altogether. There are
at most three growth events per key visit, costing O(Hm 2^(−c)) bits
of log mass. Comparing this record with total mass gives

    2A R ≤ P + E + X,        E = O(cm).

Hence A(F+R) ≤ 2P+E+2AT. For q = ⌈1/δ⌉ choose η ≤ 1/(8q) and K
large enough that 4q(2P+E) ≤ A m. The coding constants are independent
of K. Then 2qF ≤ m. Searches cost O_δ(c) per visit and leaf sorting
O_δ(m), proving the theorem.

## 5. A weaker preparation requirement for linear comparisons

For n labels put H = 1 + log* n and B = ⌈H log₂(2H)⌉. On every
minor, suppose expected linear comparisons suffice to make the
expected [independent batch gain](../packets/UNSORTED_ANCHORS.md)
D at most Cn/B for a fixed C. This suffices for **exact expected
linear comparisons**. The [previous target](KEY_FLOOD.md) had
another factor log₂(2H) in the denominator.

Indeed sample k = ⌊Kn/B⌋ anchors for a sufficiently large constant K
and use latest sampled weak predecessors as proxy keys, defaulting to
a bottom sentinel. Break ties by one public extension of the learned
comparisons. If B ≤ K solve
directly by [future splits](FUTURE_TREES.md) in expected O(Kn).
Otherwise the proxy loses at most

    j E D + n exp(−k(j+1)/n)

winners in expectation. Take j = ⌊αB⌋ with α small relative to C
and then K large relative to 1/α. Both terms become arbitrarily small
fractions of n. Finding the proxy keys costs expected linear comparisons
by shared maxima. Split them into pieces of size B. There are at most
k+1+n/B pieces, and H log₂(2HB) = O(B). Thus predicting the proxy
costs linear comparisons with arbitrarily small additional constant
error fraction. Apply [fresh repair](../repair/PREDICT.md) on every
minor. The same substitution works with the [true-input radius](../boundaries/TRUE_WINDOW.md)
at window ⌈αB⌉, using its bound directly in place of j E D.

We still lack the preparation for general matroids. For single-use
keys the theorem alone gives the existing O(n H log₂(2H)) bound.

## Checks

[GroupFuture.lean](../../LinearMatroid/GroupFuture.lean) proves aggregate
recovery given local strict optimality, and the final error inequality
given the run and mass bounds. The tree encoding, forecast algorithm
and matroid reductions are written proofs. The [binary check](../../scripts/check_group_future.py)
exercises lifting, induced graphs, rank-losing triggers and aggregate
decoding on 46,584 traversal/order pairs using small caps. It does
not simulate the population.
