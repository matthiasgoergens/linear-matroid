# Adaptive tests for all-or-nothing keys

[Switching direction](BINARY_MARGIN.md) combines these tests with their duals in successive minors, with a depth-independent noise bound.

Take m keys of q labels each, with grouped rank F. Write cᵢ for
their greedy counts, earliest first. On a binary order cᵢ ∈ {0,q}.
An ordinary call returns the canonical greedy basis of a public
matroid whose labels carry input keys, with public tie breaks.
Charge one unit per label, including repeated keys. We allow free
structural computation, arbitrary decoding and adaptive calls,
with no other access to key order.

[Agreeing rows](BINARY_ROWS.md) cost m. We show two things.

* Local tests can solve instances even when they cannot reproduce
  the answer in a single call. They also have a noise guarantee.
* Some instances require at least (1+δ)m expected volume for an
  absolute δ > 0, even with adaptive calls. These same instances
  take fewer than 4m ordinary comparisons. The open question is
  whether **some** constant times m always suffices in call volume.

## Eliminate without knowing any winners

Start with all keys live. On any subset U of live keys, choose
an ordinary matroid N with one label per key of U. Require that
every circuit C of N satisfies, for every i in C,

    F(C) − F(C − i) < q.                                      (1)

Call N and discard every key rejected by greedy. Such a key i
is last in some circuit of N, since its predecessors span it.
All the other members of that circuit precede i in the **original**
order too. Diminishing returns bounds cᵢ by the left side of (1).
So on binary orders every discarded key is a loser. Stop when the
live count is F(E)/q. All survivors must then win.

If every live set above this size admits a test with

    |U| ≤ L (|U| − rank N),     |U| > 0,

the total volume is at most L(m − F(E)/q). The test need only
exist on reachable sets. One can search without weight comparisons.
One source of tests is to restrict the original matroid to one
representative per key in U. A dependent representative in a circuit
costs at least one unit of the whole group's gain. The difficulty
is that such restrictions can be free matroids.

Another source uses no presentation at all. Choose a minimal C
with F(C) < q|C|. Removing any one key restores equality, giving
(1). Use the uniform test of rank |C|−1, or just find the last
key in C with |C|−1 comparisons. Such C always exists above the
stopping size. If one can always find one of size at most L, this
gives linear comparisons for constant L. In particular L ≤ r+1
when F(E) = rq, by starting with any r+1 live keys and minimising.
For coverage by q-sets, any overlapping pair works.

## Allow noise

For an integer a ≥ 1 require a deficit of at least q/(a+1) in
(1). Stop when q times the live count is at most F(E)+b. Predict
q on survivors and zero elsewhere. On **any** order where the
procedure reaches this threshold the total absolute error is at most

    b + 2a Σᵢ min(cᵢ,q−cᵢ).

Indeed, every discarded key has cᵢ ≤ a(q−cᵢ), so its count is at
most a times its minority mass. For live set S the error is exactly

    q|S| − F(E) + 2 Σ_{i outside S} cᵢ.

Only mistakes on discarded keys enter the charge. No independence
test on the survivors is needed. With small minority mass this
yields a forecast of the kind used in [halving](HALF_COUNTS.md),
provided cheap tests continue to exist down to the threshold.

## Three extra keys force reuse

Use the [45 planes](BINARY_ROWS.md#one-fixed-basis-with-arbitrary-decoding)
as old keys. Add three guards, each two fresh free labels, then
truncate the direct sum to rank six. Thus the grouped rank on old
keys X and guards Y is min(6,F(X)+2|Y|). Write m = 48 here.

Putting the guards last in a fixed order preserves every old binary
witness. Putting them first makes precisely the guards win. Moreover
any two guards and any old key span rank six. Two consequences follow
for every deterministic exact algorithm.

1. On **every** guard-first order all keys must be queried. If an
   old key is missing, move it just before the last guard. If a
   guard is missing, move it just after the first old key. Either
   move preserves the binary promise, changes the answer and
   leaves all observed orders unchanged.
2. Fix any spanning tree of the complete bipartite graph between
   guards and old keys. For each of its s = 47 edges (g,x), take
   a guard-first order with g last among guards and x first among
   old keys. If the first nonempty query touches a proper subset,
   it separates some tree edge. On that order, swapping g and x
   changes the answer. Some query must see both, since these two
   keys are adjacent. This repeats a key from the first query.

If the first query sees all keys it already costs m. At cost
exactly m it uses one label per key. On old-first witnesses its
output is determined by the basis of its restriction to old keys.
The chosen old basis spans all old labels, and the guards have
fixed relative order. By the plane obstruction this cannot suffice
on every witness. Some witness needs another nonempty call.

## A common distribution and disjoint sums

Take the L = 1,260 old-first witnesses with multiplicity. There
are 1,080 ordered triples and 15 choices of four coordinates times
six choices of B times two orders for the matching swaps. Complete
each suffix in a fixed order on the remaining keys, with guards
last. Include each guard-first tree order mL+1 times. Write
D = (mL+1)s+L for the list length.

A proper first query spends at least sm+1 on the s guard orders
combined. The repetitions pay even for a saving of m on every old
witness, with one unit left. A full first query spends at least m
everywhere and at least one extra unit somewhere on the old list.
Hence average cost is at least m+1/D. Exactness is required on
all binary orders, including those outside the list.

For k disjoint copies use independent draws and concatenate in
fixed block order. Fix all orders except one. Any mixed helper
can be simulated on that block alone by contracting the labels
in earlier blocks and deleting those in later ones. Earlier
decisions are known. Later decisions are known too, since the
selected prefix spans the whole prefix and the suffix order is
fixed. This simulation charges exactly the occurrences in the
chosen block. Condition, average and sum to obtain k(m+1/D).
Fixing random coins preserves correctness and termination almost
surely on the finite input domain for a Las Vegas solver. Hence
some input costs at least this much in expectation, giving
δ = 1/(mD). Yet each copy has r = 3, so the local test above uses
at most three comparisons per discarded key.

[Lean](../../LinearMatroid/BinaryTests.lean) verifies the marginal
bound, list-level forecast error and mixture arithmetic. The circuit,
guard and direct-sum arguments are written proofs.
