# Learning a short list of possible dual prices

[One sample for every surviving order](../sampling/UNIFORM_FILTER.md) gives deterministic O(n log₂(2t)) comparisons when Dₜ, the direct sum of t parallel pairs, is excluded as a minor.

**Update.** [Closing components](../general/SEAL.md) gives a general
O(n (1 + log* n)²) expected comparison bound and a transfer for
excluded direct sums without line bounds.

**Update.** [Price ranges](CIRCUIT_PRICES.md) give expected linear
comparisons when excluding a fixed direct sum of circuits, without
a field or line-length hypothesis.

**Theorem.** Write Dₜ for the direct sum of t parallel pairs. On any
n-element matroid excluding Dₜ as a minor, a Las Vegas algorithm
finds a minimum basis with expected **O(n log₂(2t)) weight comparisons**
on every input. No representability hypothesis is needed. Unweighted
search can be exponential. The algorithm never receives a basis,
prices or the order of the witnesses used in the proof.

This removes the staircase exclusion from the [two forbidden
minors](../structure/PAIR_STAIR.md) result for expected linear comparisons at
fixed t. The older result is deterministic. A staircase can be
arbitrarily long here.

## The price criterion for arbitrary matroids

Use strict increasing priorities with public tie-breaking. Write
r(x) for position from 1 to n, and G for the greedy optimum.
A **price** is a gap numbered 0 through n, the number of labels
below it. Suppose a vector p of prices satisfies, for every exchange
b in G, y outside G with G−b+y a basis,

    r(b) ≤ p(b) ≤ p(y) < r(y).                                 (1)

Thus an exchange points from a label below its price to one above
its price. See the [LP dual](PRICE_BANDS.md). No comparisons to
numerical ranks are available.

Given a public menu of L vectors including one satisfying (1),
we can deterministically predict a basis H with

    |G − H| ≤ εn

using O((n + log₂ L)/ε) comparisons for any 0 < ε < 1.
A menu of size exp(O(n)) on each minor and its dual therefore
suffices for expected linear exact optimisation by [prediction
and repair](../repair/PREDICT.md). The menu need only contain prices.
It need not specify which labels win.

## 1. Insert only at forecast slots

Process the labels in any public order. Maintain a certified sorted
chain C, initially empty. Start one record for each price proposal
and each ordered binary tree shape with n internal nodes. All start
with unit mass. Initially the whole tree belongs to the one empty
slot in C. During the algorithm the record assigns absolute ranks
to retained labels and keeps one subtree per gap. Its number of
internal nodes equals the number of unused ranks in that gap.

At arrival x each record forecasts slot j equal to the number of
retained ranks at most p(x). The true insertion slot i counts the
retained labels cheaper than x. A slot test compares x with one
chain member. Set F = 2^b for a positive integer b.

* Mark every slot with forecast mass greater than total mass / F.
  There are fewer than F marks. Binary search the marked slots to
  see if i is one of them. Testing equality and the direction of a
  miss needs at most two comparisons to chain neighbours.
* On a hit insert x there. In each record expose the root of
  the tree for slot i. Discard the record if this is a leaf.
  Otherwise assign x the rank immediately after the ranks of the
  left subtree within the gap. Replace the tree by its two subtrees,
  left then right. The record keeps its mass.
* On a miss leave x out. Multiply by F the mass of every record
  whose forecast is in the open interval between the two consecutive
  search marks containing i.

There is one important implementation detail in the last rule.
**Also mark spill boundaries.** Sweep the slots, accumulating
forecast mass. Whenever this exceeds total mass / F mark the current
slot and reset the accumulator. This already marks every heavy
slot and uses fewer than F marks. Each remaining open interval
has mass at most total mass / F. Use exterior sentinels beyond
both ends. Thus the total mass grows by at most a factor two per
arrival, and we spend O(b) comparisons per arrival.

Fix a true proposal. Section 2 shows that some initial tree
predicts every retained rank correctly. Let D count omitted labels
with i = j for that record at arrival. Each such omission boosts
it by F. The initial number of records is at most L·2^(2n+1), so

    bD ≤ 3n + 1 + log₂ L.                                     (2)

Afterwards, for **every omitted label except these D**, a retained
label separates it from its price. This is permanent. If x was
below its price, some chain label c has r(x) < r(c) ≤ p(x).
If above, some c has p(x) < r(c) < r(x). This observation lets
us ignore the actual location of x for the rest of the search.

## 2. The rank bill is linear even for adaptive retention

Take the actual run, including all its adaptive choices. At the
end fill each gap by any tree with one internal node for each
unused rank. Undo insertions from last to first. Undoing x joins
the trees immediately to its left and right under a fresh root.
That root has exactly the right in-order position for x. Misses
change nothing. We end with one tree of size n.

Replay this tree forward. At each insertion its root in the
selected gap supplies the actual rank. The run itself already
included this record among all the others. Choosing it in hindsight
does not change a single mark. This is why no random arrival order
or independence assumption is needed.

Write one bit per node in preorder, distinguishing a leaf from an
internal node with two ordered children. There are n+1 leaves and
decoding is unique. This proves the count used in (2).

In an implementation, group records with the same proposal and
retained ranks. In a gap of size g the possible shapes still have
equal mass since no probe ever inspected their interior. Splitting
into sizes l and r therefore has fraction Cat(l)·Cat(r)/Cat(g),
where Cat is the Catalan sequence counting these trees.

## 3. Probe the final chain once

Rebuild a fresh menu of records from all price proposals and all
possible increasing rank assignments to C. There are at most L·2^n
records. For each x outside C forecast its two neighbours around
the proposed price, i.e. members j and j+1 of C with one-based
indices, where j again counts chain ranks at most p(x). Use blanks
at the ends. The [row lemma](CHAIN_PROBE.md#the-row-lemma) with
two rows per label settles all but

    R ≤ (3n + log₂ L)/b

of these comparisons for the true record in O(bn) comparisons.

Take any strict order extending the actual comparisons, and return
its greedy basis H. For an exchange in (1) neither endpoint of
which is exceptional in either phase, b is known to be at or before
chain member j(b), and y at or after member j(y)+1. For retained
endpoints this follows from (1) directly. For omitted endpoints
the strict separations in Section 1 guarantee the respective
neighbours exist and the probes give those inequalities.
Since j(b) ≤ j(y), the exchange cannot be reversed.

The [inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
pairs all of G−H with H−G by disjoint reversed exchanges of G.
Thus |G−H| ≤ D+R. Taking b = ⌈(7 + 2 log₂(L)/n)/ε⌉ suffices
for n positive, by (2). If the menu misses (1) on edges covered
by k labels, simply add k to the error bound. One may also start
after any comparison preparation and ignore already certified edges.

## 4. Counting prices via a forbidden minor

Fix G for the count. For each nonloop y outside G select its
most expensive exchangeable winner a(y). This assignment costs
at most 2n bits. Send just the number of times each winner was
selected in unary with terminators. Among assignments to neighbours,
the real one uniquely maximises the sum of the selected ranks,
so no other assignment has those counts.

Let W be the distinct selected winners. Record that every other
winner adjacent to y precedes a(y), and take transitive closure.
On W this partial order has width less than t. Indeed, for every
member w of an antichain choose a y with a(y)=w. No other antichain
member is adjacent to that y. Contract the basis outside the
antichain and restrict to the chosen pairs. Each y is parallel
to its w, since its fundamental circuit now contains just that
winner and itself. The retained winners are independent. Thus an
antichain of size t would give the forbidden Dₜ minor.

At most t choices for the next minimal element suffice at each
step to specify the true order on W. Send its set of absolute
ranks in n bits. This determines all the following prices.

* For each nonloop y outside G take p(y) = r(a(y)).
* For each winner b with any neighbours take p(b) equal to the
  least price among its neighbours.
* Use arbitrary fixed prices on isolated vertices.

Every exchange satisfies (1). Including the n bits for G, the menu
has log₂ L ≤ 4n + n log₂ t. It can be enumerated without any
weight information. Repeated descriptions do no harm.

Finally Dₜ is self-dual and the exclusion persists under minors.
Use the predictor with ε = 1/96 at every call of the three-child
repair. It costs O(n log₂(2t)) at the root and the expected total
child size is a fixed fraction below the parent size. This proves
the exact bound. No promise on the weights is used.

## What remains for general matroids

Unrelated parallel pairs can have their groups in arbitrary order.
A single global vector of absolute prices could then require
factorial advice, although the obvious pair comparisons are cheap.
Indeed on consecutive pairs each price is forced into its own gap.
One direction is to prepare comparisons that leave **only the
unresolved exchanges** with a small price menu. Another is to let
different regions keep separate chains. The [late matching
barrier](../lower-bounds/MATCHING_ADVICE.md) cautions against assuming that an
arbitrary short list of possible unsorted partners will do.

## A preparation target

After a transcript P, form the graph on any candidate basis with
just its exchange edges still incomparable in P. The argument in
Section 4 applies verbatim to this graph if its largest induced
matching has size less than t. The graph need not itself describe a
matroid. The counting argument uses only that the selected maximum
of each neighbourhood must follow its other members. Also, one may
drop a set of k vertices before counting. Sending that set costs
at most n bits. Thus a sufficient step toward the universal conjecture
is to make O(n) expected comparisons so that, at the **actual**
optimum, deleting at most n/192 vertices leaves bounded induced
matching number in the unresolved graph. Take ε = 1/192.
Neither the optimum nor the exceptional set need be identified.
It suffices to bound the expected deletion count. The graph here is
formed *after* discarding comparable edges, which can create new
induced matchings.

## Checks and formal scope

[PriceChain.lean](../../LinearMatroid/PriceChain.lean) proves that the
antichain gives diagonal exchanges and distinct mates, proves
parallelism and the exact minor rank formula on every query set,
and checks the slot separator, chain inequality, large-gap extreme
and mass accounting implications. [GapTree.lean](../../LinearMatroid/GapTree.lean)
proves the tree encoding length, prefix decoding, compatibility
with every legal gap history and the combined budget given the
mass inequalities. The searches, price menu count and composition into an exact solver remain
written proofs. The earlier [repair](../repair/PREDICT.md) and
[exchange matching](../exchanges/EXCHANGE_PACKING.md) notes describe their own
Lean scope.

[The executable check](../../scripts/check_price_chain.py) enumerates orders to
construct the price menu for two binary examples and the Vámos
matroid, then runs 1,080 searches at three probe depths. It tracks
integer masses by counting tree shapes, checks that counts identify the selected
neighbours and that available choices give independent pairs, and
tests the final edge inequalities by transitive closure. The check
uses true ranks only for menu enumeration, comparisons and audits.

[Encoding dual price differences](PRICE_DIFFERENCES.md) uses one
exchange forest to avoid sending all prices separately.
