# Probe a price chunk without solving the projection

When every row nominates the same label, [random pivots](RANDOM_ROWS.md)
can make only one decision in a round. In a uniform matroid the rows
that win are simply the cheapest ones up to some cutoff. How can we
sample that cutoff when several groups compete and the matroid itself
is arbitrary?

**Prediction theorem.** Choose any basis B and use its complement
as the reversed dual basis. Partition each of these bases into groups.
The two partitions can be unrelated. Work in the orientation of each
group G, so an original outsider is a row of the dual. Define two
prices on the **actual order only**, summed over all groups.

* e counts the fewest changes to row membership making the winning
  rows in each group a cheap prefix within that group.
* d counts winning rows b in their respective orientations that stop
  winning when the rows of the same basis outside their group are
  contracted. The other candidates are still present.

For any integer t ≥ 1, in expected O(n log₂(2+t)) comparisons we can
predict the minimum basis with expected symmetric difference at most

    2e + d + n/t.                                                (1)

Group preparation costs extra. There is no minimum group size, bound
on group count, or requirement about prefixes in other orders. We
do not know which terms of the bound are small. Compare the
[packet predictor](../packets/PACKET_FLIP.md), which tests prefix errors
on several rounded orders and uses a bound on the number of packets.

The price d is the tradeoff. Combining groups only decreases it,
by diminishing returns. Refining groups only decreases e. The empty
and full prefixes are allowed. For instance, taking one group per
orientation always gives d = 0. Taking singletons gives e = 0 and
charges every winning row that fails to nominate itself.

## A rank test for one row

Write C = B − G and let P be everything cheaper than row b in G.
Ask whether

    rank(C ∪ P ∪ {b}) > rank(C ∪ P).                             (2)

A yes certifies a global winner. A no can miss a winner. Exactly d
rows would give such false negatives if tested across both copies.
The projection M/C has rank |G| and depends on G alone.

A batch of m probes with sum of projection ranks R costs expected
O(n log₂(2+R/n)) comparisons for distinct tested rows in each copy.
Use [active comparison spans](../batches/CELL_SPAN.md) on cells
(x,b), active for x cheaper than b. The matroid on cells is a direct
sum, one copy of the requested projection per target b. An active
spanning set gives, for each b, a subset of P of the same projected
rank as P. This subset is interchangeable with P in (2). Run the
two orientations separately. Nothing requires sorting the common
labels, or discovering an optimal basis in any of these projections.
Here m ≤ n.

## The predictor

In each group of size g divide the rows into consecutive chunks of
size ⌈g/t⌉ except possibly a short last one. Repeated median selection
at chunk boundaries costs O(g log₂(2+t)) comparisons. The order within
a chunk stays unknown. Pick a uniform row in each chunk and give the
whole chunk its answer to (2). Complement the dual predictions.
The sum of projection ranks is at most Σ t g = tn.

In a chunk let a rows be projected winners, b global winners hidden
by contraction, and c actual losers. Here all three counts refer to
the current orientation. At size s = a+b+c the expected number wrong
is exactly

    [a c + (b+c)(a+b)] / s ≤ 2(a+b)c/s + b.

Take an optimal fitting prefix in each group. In a chunk on just one
side of the fitted boundary the first term is at most twice the number
of fit errors there. At most one chunk per group straddles the
boundary. For this chunk the first term is at most s/2 ≤ g/t since
a straddling chunk has at least two rows. Sum to prove (1). In
particular there is no additive rounding penalty per small group.

## Consequences for exact optimisation

* **Fresh preparation.** A linear-comparison procedure obtaining
  E[2e+d] ≤ c n on every matroid for a fixed c < 5/32 would suffice
  for the general conjecture. Take t constant with c+1/t < 5/32
  and apply [thinned prediction repair](../repair/THINNED_SQUARE.md).
  This remains an open sufficient condition. It allows the choice of
  groups and basis to depend on earlier comparisons.
* **One preparation.** Write H = 1 + log* n, L = ⌈H log₂(2H)⌉ and
  K = min(n,2e+d+n/t). The [single prediction bound](../repair/ROOT_REPAIR.md)
  gives an always correct solver with expected cost

      O(n log₂(2+t) + L K (1 + log₂ min(L,n/K))).

  Here the groups are fixed given the preparation. One may average
  over preparation as well. The error charge is within constant
  factors of the increasing concave function
  k log₂(2+min(L,n/k)), so the mean error suffices. In particular
  for e=d=0, choosing t = ⌈L log₂(2L)⌉ gives **O(n log₂(2H))**
  expected comparisons. This is a single-input guarantee, with no
  assumptions on the minors encountered during repair.
* **Short menus.** If each group has a known list of at most a
  constant number of possible prefix lengths, test the last row
  of every positive proposed prefix. Use the largest passing length,
  defaulting to zero. Selection locates those rows at linear cost.
  With e=d=0 and correct lists this is exact. More generally, if the
  true patterns are prefixes and the lists contain the true lengths,
  groups with no missed projected winner are solved. Always verify
  the proposed basis by the usual [comparison verifier](../../THEORY.md#verification-and-sampling)
  and fall back on failure. This costs expected O(n) on the promise.

## When the groups are hidden

Use either orientation. For each actual cheap prefix P look at the
row matroid Nₚ with rank rank(P ∪ S) − rank(P) on row sets S.
Suppose there is one hidden partition into blocks such that, **on
the unseen rows B − P**, Nₚ is a direct sum of uniforms within those
blocks for every P. Ranks may change arbitrarily subject to the
matroid axioms. The choice of partition can depend on the order.
The test uses the whole interleaved prefix, unlike the
[old-basis prefix condition](PREFIX_BLOCKS.md).

**Group the rows by equal singleton nominee.** This takes expected
linear comparisons by shared minima. Then e=d=0 in this orientation.

Indeed a row b first ceases to be a coloop of Nₚ when its nominee
arrives. The coloop test is precisely whether P lies in the
hyperplane spanned by B − b. Here we retain seen rows as loops.
Before the first rank loss on unseen members of a hidden block,
departing rows can nominate themselves individually. At the first
step at which unseen members cease to be coloops, they all do so
at once, by uniformity. A single step cannot hit two blocks in this
way. More explicitly, on adding x each block's rank on its **full**
row set can only decrease, and the sum decreases by at most one.
Losing coloop status from a free block while its row remains unseen
requires a decrease in that block. A self-nominating departure also
requires a decrease, and leaves the other unseen members of its
block free. No row can recover coloop status, by the hyperplane
test. Thus each nonsingleton nominee group consists of the remaining
rows of a single block at its first such loss.

For a member of that group at its own test, the rows of its hidden
block omitted from the group have already appeared. They are loops
in Nₚ. The other blocks are independent summands. Contracting the
complement therefore has no effect on the row test. Singletons that
nominate themselves already win their probe, and a final singleton
of a hidden block satisfies the same summand argument. This proves
d = 0. A losing row is a loop just before it arrives, so by uniformity
all still unseen members of its block are loops too. This proves e = 0.

If the uniform-block condition holds on the **full** rows including
seen loops, then after the first row in a block appears the whole
block has rank zero. Hence the lists {0,1} work, giving the exact
linear bound when this holds on both sides. More generally, if a
block can contain at most c actual winning rows for fixed c, use
0 through min(c,g) on its nominee groups. For the unrestricted
unseen-row condition the single-input bound above still has a
logarithmic factor in H. An ordinary uniform matroid itself is
of course solved directly by selection.

## Checks

[RowProbes.lean](../../LinearMatroid/RowProbes.lean) proves the rank
test with a spanning certificate, the split test, loop propagation,
the full-row obstruction, the chunk inequalities and rounding.
The group discovery, probability and algorithmic assembly are written
arguments. [check_row_probes.py](../../scripts/check_row_probes.py)
checks the bounds over all 4,203 matroid, basis and order triples
through four labels, including 14,193 choices of a nonempty row group.
It tests all hidden partitions, including 8,195 unseen-row and
4,179 full-row witnesses.

[Release queues](RELEASE_QUEUES.md) characterise the unseen-row condition
by ordinary selections for every contraction of reference rows. They
also give an exact bottleneck algorithm with sparse candidate lists.
