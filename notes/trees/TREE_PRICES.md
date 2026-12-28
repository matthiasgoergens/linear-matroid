# Comparing across overlapping quota trees

[Simultaneous packs](SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

**Update.** [Shifted budgets](PRICE_BUDGET.md) give an explicit
O(n/δ) comparison bound for the simultaneous lemma.

**Theorem.** Suppose a matroid's independent sets are exactly the sets
satisfying k laminar systems of upper quotas, with arbitrary overlap
between systems. For fixed k we can find a minimum basis in **expected
linear comparisons on every input**. The answer is exact. The algorithm
uses free, potentially exponential, unweighted computation. We assume
the intersection defines a matroid.

Equivalently one can colour all circuits with k colours so each colour
passes the [component test](CIRCUIT_FOREST.md). Indeed a circuit must
violate a quota in some system and all its proper subsets survive.
Conversely every dependent set contains a circuit. One can search for
a presentation without inspecting weights.

The key is a deterministic comparison procedure on a single tree.
It knows neither the winners nor the quotas. Think of every department
with a full delegation marking its door. A rejected applicant walks up
to the first marked door. We want comparisons with **all** delegates
behind that door, even though other departments may have rejected
other applicants for completely different reasons.

## From comparisons to a basis

Use strict priorities, cheapest first, with a public tie break. For the
true greedy basis G, mark every quota S tight at G. For any outsider y,
some system excludes the fundamental circuit C of y at G. Its violated
quota contains C (otherwise a proper subset violates it), has capacity
|C|−1 and is tight. Take the **smallest** tight quota containing y in
that system. It too must contain C, since adding y to its winners
creates a dependent subset of G+y. Thus its winners are precisely
C−y, all cheaper than y. Assign y to this system. Loops cause no
difficulty.

Apply the lemma below separately to each tree with δ = 1/(96k), k ≥ 1.
Take any linear extension of all recorded comparisons and compute its
greedy basis H for free. Every true exchange b → y reversed by this
extension touches the union of the exceptional sets. By the
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
there are |G−H| disjoint such reversals. Hence |G−H| ≤ n/96.

This prediction works on every minor. To contract a set, keep a basis
of it fixed, subtract its occupancy from each quota and remove the
contracted labels from the rows. Restriction just erases labels.
Merge duplicate rows by taking the smallest quota. On a dual minor
predict on the corresponding primal minor in reverse order and
complement, preserving the error. Now apply [fresh prediction and
repair](../repair/PREDICT.md). This last step uses randomness.

## A simultaneous tree lemma

Fix a public rooted tree with n labelled leaves. Include singleton
leaves and the whole set, suppress redundant unary nodes, and identify
nodes with their leaf sets. Use Oδ(n) deterministic comparisons.
The same transcript must work for every following choice made afterwards.

* Choose a set W of winners and mark any nodes.
* Designate any number of outsiders y outside W for which the first
  marked ancestor S(y) exists and all of W inside S(y) precede y.

**Guarantee.** There is a set Z of at most δn leaves, allowed to depend
on the choice, such that the comparisons imply b < y by transitivity
for every designated y and b in W ∩ S(y) with both endpoints outside Z.

Here and below prices are used only in the proof. Give a node the price
of its dearest winner, or bottom if empty. Prices increase weakly upwards.

### Paths and their inputs

Give a node of size s binary scale floor(log₂ s). Edges joining equal
scales form paths, since a node cannot have two children of its own
scale. Process paths of internal nodes bottom up. Each child hanging off
a path P supplies one input group, attached at its parent on P. These
groups partition the leaves under the top of P. A group is a singleton
or the output of a lower path.

Give a group the price of the first marked ancestor of its attachment
(including the attachment), or infinity if absent. These prices increase
weakly in attachment order from bottom to top. In particular, for a
desired pair b,y with S(y) on P, let U,V be their input groups.
Every winner in U is at most the group price of U, and

    price(U) ≤ price(V) = price of S(y) < y.

Indeed the attachment of U lies at or below S(y), so its first mark
lies there too. This works even for U = V. The algorithm will compare
representatives of the input groups on P **before** combining them
into the output group.

### Summarising a group in both directions

Use band j = floor(log₄ s), combining two successive binary scales.
Fix a large positive integer J. The pack capacity qⱼ is 1 for j < J
and 2^j otherwise. Each summary has two partitions into packs, each
of size at most qⱼ. In the upper partition every pack has a certified
maximum representative, in the lower a certified minimum. Start with
singletons. To form a path output combine its groups by repeatedly
merging the two smallest current sizes, breaking ties publicly.
These auxiliary unions need not be tree nodes.

At a merge of size s, separately in each direction sort the child
packs by representative. Greedily concatenate consecutive packs up
to capacity qⱼ, without splitting. Child packs fit by monotonicity.
Use the last representative for upper packs and the first for lower.
There are at most 2s/qⱼ + 1 packs per direction since consecutive
output packs together exceed capacity.

For a fixed hidden choice charge at most two packs per merge to Z.

* In the upper merge use the true maximum winner in the union as cut
  (bottom if none). Discard the output pack, if any, whose input
  representatives straddle the cut (≤ versus >). Every surviving
  winner has upper representative at most the cut by induction,
  since the child cut was no larger.
* During all merges of P consider only designated outsiders under
  its top whose first mark is **strictly above** that top. They all
  have the same first mark. Use its price as cut and discard the
  straddling lower pack, if any. Every such surviving outsider has
  lower representative strictly above the cut. Indeed it arrived
  with this property from a singleton or a lower path where it was
  also exported to that very same mark. Each auxiliary merge
  preserves the property. If there are no such outsiders skip this
  charge.

No pack straddles at capacity one. Discarding is only bookkeeping
in the proof. Thus for the desired pair on P, the input representatives
a (upper for b) and d (lower for y) satisfy

    b ≤ a ≤ price(U) ≤ price(V) < d ≤ y.

The outer links are certified comparisons or identities. The middle
inequalities are hidden. We next certify a < d except for a further
small charge.

### A chain with a changing comparison budget

On each path take the distinct input representatives as keys, counting
a representative shared by both directions once. It belongs to just
one group. Keep a sorted chain of retained keys, initially empty.
Process groups by **decreasing band**, in any public order within a
band. The separate attachment order is used for price guesses only.

At the start of each nonempty band j restart the records of the
[forecast slot algorithm](../prices/PRICE_CHAIN.md#1-insert-only-at-forecast-slots)
but keep the chain. Let M be the number of keys in this path's bands
≥ j, including the entire current band. Guess the following data with
unit mass per record.

1. In attachment order, a nondecreasing list of M cuts in 0,…,M,
   counting keys in this prefix at most each key's group price.
   There are at most 4^M lists by stars and bars.
2. The absolute ranks in this prefix of the retained chain, in order
   (at most 2^M choices), and a binary tree shape for each gap with
   as many internal nodes as unused ranks there (product at most
   4^M by the Catalan bound).

For each current key x a record forecasts the slot h counting retained
ranks at most its guessed cut. Set B = K(j+1)² for a positive integer K,
F = 2^B. Scan slots in order, marking a slot and resetting the running
mass whenever accumulated forecast mass exceeds total mass divided
by F. There are fewer than F marked slots. Binary search for the actual
slot i among them, testing against both neighbours where present.
On a miss test the bracketing marked slots as well. This costs O(B)
comparisons and identifies the open interval of unmarked slots
containing i, using exterior sentinels.

* On a hit retain x. Within each record split the gap at its tree
  root, assigning the corresponding inorder rank to x. Discard the
  record if the gap had no internal node.
* On a miss omit x and multiply by F the mass of records forecasting
  in that same open interval. This at most doubles total mass.

There is a surviving truthful record. Use actual cuts and ranks and
in each gap put the first future retained key at the root, repeating
recursively on either side and filling unused intervals arbitrarily.
This retrospective construction works for the actual adaptive run.
Since final mass is at most 2^(6M), at most 6M/B misses boost this
record. Charge the packs of each such key to Z, at most 2qⱼ leaves.

Every other key at or below its price has a certified upper link to
a chain key still at or below that price. A retained key links to
itself. On an uncharged miss i ≤ h and a marked slot t separates
them with i < t ≤ h. The next marked slot after i suffices. Chain
member t (one-based) was compared and is the link. Symmetrically
above price we have h ≤ t < i and member t+1 gives a lower link
strictly above price. All links persist through restarts. Thus the
links for a and d are ordered in the final chain, certifying a < d.
We never need to locate the omitted keys in that final chain.

### Accounting even on a comb

In a fixed band j the input groups have total size at most 2n across
all paths. Each leaf visits at most two group tops in that band, one
per binary scale (including a singleton). Auxiliary merge sizes in
that band sum to at most 24n. To see this, follow a leaf in one
smallest-first merge run. After a merge of size s all other groups
have size at least s/2. After the next merge involving this leaf
the remaining groups still have size at least s/2, so two further
merges at least double s. Hence at most four visits in one band
per run. There are at most two runs ending in that band and one
leaving it upwards along the leaf's route. The stated bound has slack.

Consequently there are at most 24n/4^j merges in band j. Each child
has O_J(2^j) packs by its own size bound. Sorting costs in total
O_J(n) since the series of (j+1)/2^j converges. The two straddling
packs cost at most 96n/2^J leaves in all.

There are at most 12n/qⱼ input keys of band j across paths, using
qⱼ ≤ s. Hence the sum of prefix lengths M at band j is at most
12n(J+2)/qⱼ by the geometric tail. The additional charge for boosted
misses is at most

    sum_j 12 qⱼ · 12n(J+2)/(qⱼ K(j+1)²) ≤ 288n(J+2)/K.

Choose J and then K so each charge is at most δn/2. The comparison
bill for the chains is O(n sum_j K(j+1)²/qⱼ) = Oδ(n). This proves
the lemma, including trees of unbounded height and degree.

## Why circuit coverage helps

Take t disjoint copies of the rank-three vector matroid on
a,b,a+b,c,a+c over the binary field with a,b,c independent.
Each copy needs just the rank cap three and caps two on its two
triangles through a. Put one triangle per copy in each of two trees,
including all copy caps in both. For t ≥ 2 truncate to rank 2t+1
by adding one root quota. This makes the example connected. Any
pair extends to an independent set of size 2t+2 before truncation,
which becomes a circuit afterwards. Yet choosing either triangle in
each copy gives 2^t pairwise intersecting incomparable cyclic flats
(the unions). Covering **all cyclic flats** by laminar families
therefore needs exponentially many families.
Even writing the rank as a pointwise minimum of laminar matroid
ranks takes at least 2^t terms. Each term N is a relaxation. Suppose
it agrees on such a union F of triangles. Take two elements per
triangle as a basis B of F. Adding the missing y of a chosen triangle
T to B must violate a quota in N. The quota contains T, since
removing either other member restores independence, and lies inside
F, since B+z stays independent for every z outside F. If N agrees
on two different unions, a copy where their triangles differ gives
two intersecting incomparable quotas, impossible.

The argument only needs the displayed exchange inequalities on the
actual order. A possible next step is to find trees covering most
fundamental exchanges after a cheap preparation, allowing any
remaining exchanges to touch a small exceptional set. No bounded
number of trees for arbitrary matroids is established here.

## Verification scope

[TreePrices.lean](../../LinearMatroid/TreePrices.lean) proves first-mark
monotonicity and export, uniqueness of a straddling pack, preservation
along safe repacking routes and the final comparison certificate from
separated slot tests on a shared chain. It assumes the slot and route
invariants. The construction, global accounting and theorem above
remain mathematical proofs. Run `python3 -B scripts/check_tree_prices.py`
for random checks of the path decomposition, both pack directions
and size charges. This test omits the exponential forecast phase.
