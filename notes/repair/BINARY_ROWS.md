# When a whole key wins or loses together

[Five independent passes](ROW_VOTE.md) improve the near-agreement bound to O(k) expected errors and give exact recovery at the minority scale.

[Adaptive tests](BINARY_TESTS.md) extend the negative result to adaptive volume m and give a circuit-based alternative with a noise bound.

Suppose m keys have q copies each. Call an order binary if every
greedy count is either 0 or q. This case already contains arbitrary
ordinary matroids, by taking q copies of the same matroid on the
keys. Does the promise let us spend just **one occurrence per key**
in ordinary basis calls?

* For sums of ordinary ranks, yes, adaptively. Even near agreement
  suffices for a forecast, with a quantitative error bound below.
* A single fixed matroid need not reproduce the normalised answers.
  Even on sums of ordinary ranks, exact numerical recovery by
  rescaling the greedy counts can require the full denominator q.
* With arbitrary decoding, one fixed matroid of total size m still
  fails in general, even if we can choose any representation. The
  example is a vector matroid with two copies per key.

As in [minor halving](../lower-bounds/MINOR_HALF.md), the fixed
helper reports its canonical basis only. Structural computation
is free. These are exact obstructions on a promise, not lower
bounds on general approximate halving or on comparison trees.

## Spend one occurrence per key adaptively

Let rows be ordinary matroids on subsets of the keys, at most one
occurrence per key per row. Assume every key occurs. If all rows
containing a given key agree on its membership, do the following.

Visit the rows in any order. Contract all previously named winners
of this row and delete all previously named losers. Solve the
remaining minor and record its decisions permanently. Skip empty
calls. By induction each forcing is correct, so all newly recorded
bits agree with the original row. The total ordinary solver volume
is m with **zero other comparisons**. The answer gives every row
basis. For q occurrences per key, unanimity is precisely the binary
promise on the sum of ranks.

If only a grouped rank is given, we can search for a row presentation
without using comparisons. Exact counts [recover the original
basis](COUNT_REPAIR.md#from-counts-to-answers). The procedure also
works with any public family of rows covering the keys whose votes
are known to agree with the target on promised orders, regardless
of their behaviour on other orders.

## Near agreement

Fix an input order and any binary target on the keys. Suppose we can
sample a row so each key is present with the same probability p > 0.
Let pK be the expected number of wrong votes in a sampled **original**
row against this target. Process independent rows as above until all
keys have been visited. On any run only the first visit to a key
pays for a label. The expected number of wrong final bits is at most

    2√(mK) − K.                                                (1)

Neither the target nor K is needed. We can skip draws containing
no fresh keys by conditioning on a nonempty visit. This changes
neither the law of the processed rows nor the result.

To prove it, allow a dummy empty row to dilute p arbitrarily while
keeping K fixed. With e wrong bits committed so far, the expected
number of fresh mistakes is at most pK + pe. Indeed the change on
unfixed keys from forcing old decisions costs at most the number
of wrong forcings relative to the original row, by
[spill](../prediction/BATCH_SPILL.md#force-one-batch). A mistake
relative to the target can come from that row's original errors
on fresh keys, or this spill. On old keys charge the spill to the
row's original errors and the wrong committed bits in the row.
These charges count original errors at most once.

After j draws the expected errors are therefore at most
K((1+p)^j−1), and the expected unvisited count is m(1−p)^j.
Charge every unvisited key as a future mistake. For K > 0 take
j = floor(log(m/K)/(2p)) with natural log and let p decrease to
zero. Inserting dummy draws does not change the final distribution.
This gives (1). For K = 0 use unanimity directly.

For a q-regular incidence pattern take a uniform row and target
the majority at each key. Put v = qm, let x be the actual counts,
and let k = Σ min(xᵢ,q−xᵢ). Then K = k/q. Predict q or zero from
the recorded bits. The expected total absolute count error is at most

    k + q(2√(mk/q) − k/q) = 2√(vk).

More generally for a different grouped target with counts in [0,q],
if the votes approximate its threshold bits with parameter K, add
q times (1) to the target's own distance from those endpoints.
This permits changing the representation approximately.

For example, if k/v ≤ 2^(−34), the forecast error is at most
v/65536. On dense instances m ≤ v/2 the adaptive calls fit the
half-volume budget outright. To use this within a general
[halving recursion](HALF_COUNTS.md) one still needs a rule for
the other inputs, including arbitrary repair children.

## A denominator forced by binary orders

Take all q-subsets of q(q+1) vertices as keys, q ≥ 2. The grouped
rank F counts vertices covered. Each vertex supplies a rank-one
row on the keys containing it. Any partition into q-sets is a
matching of q+1 keys and gives a binary order by putting it first.

Suppose a normalised integer submodular g has greedy increments
(t/q) ΔF on every binary order, for a positive integer t. Then
**q divides t**. No restriction on the representation of g is
needed. In particular the preceding adaptive procedure works
where a single numerical ticket per key cannot.

For a vertex set U write K(U) for the keys contained in U.
Whenever |U| is divisible by q, put a partition of U first,
then all remaining keys in K(U), then a partition of the outside
and finally everything else. This is binary, so g(K(U)) = t|U|/q.
The same equality holds on any subfamily of K(U) containing a
partition of U, by the same order argument.

Take a set S of q+1 vertices. Partition the remaining vertices
into q+1 petals of size q−1. For each petal D the family K(S ∪ D)
has value 2t. Their union contains a full matching, by assigning
one distinct vertex of S to each petal. Intersections with the
union of previous families are exactly K(S). Submodularity gives

    (q+1)t ≤ (q+1)2t − q g(K(S)),
    g(K(S)) ≤ t + floor(t/q).

Two keys differing by one vertex lie in such a family. Their pair
has value at most g(K(S)) if g is monotone. For a general signed g,
each key has final marginal zero, as a matching avoiding that key
can come first and that key last. Thus g is monotone as well.

Now slide from one key to a disjoint key by changing one vertex
at a time. After the first key, each addition costs at most
floor(t/q) by diminishing returns against just its predecessor.
The endpoints alone have value 2t. Hence t ≤ q floor(t/q), proving
divisibility. The full key set is convenient but only the q
successive sets S and the partitions certifying these bounds are
needed if one keeps monotonicity as a hypothesis.

## One fixed basis with arbitrary decoding

Here is a separate example on 45 keys. Use six coordinates over
the field of five elements. Each key is a plane (a two-dimensional
subspace), represented by two labels forming a basis of that plane.
Take the 15 coordinate pairs. In each four-set of coordinates add
two planes, the graphs in those four coordinates of M and 2M, with

    M = [1 1]
        [1 2].

Use increasing coordinate order, first two as domain. The graphs
meet trivially since M is invertible. Each meets every coordinate
pair in that four-set trivially, since every two columns of the
generator [I | M] or [I | 2M] are independent. The matrices are
symmetric. Thus each graph and any coordinate pair there span the
four-space.

Suppose a fixed helper matroid on at most 45 occurrences, each
carrying one of these keys, permits arbitrary decoding of the
binary winners from its optimum on all binary orders. Consider
three pairwise complementary planes U,V,W in one four-space.
Compare the orders beginning U,V,W and U,W,V, then the coordinate
pair on the other two coordinates, then an identical suffix.
Both are binary and their winners differ. Every key participates
in some such decisive adjacent swap. Omitting it would leave the
helper order identical. Hence every key occurs exactly once.

In an ordinary matroid an adjacent swap changes greedy's basis
only if the swapped labels become parallel nonloops after the
prefix. Both must increase rank alone and the pair must increase
it by just one. Later prefix sets are unchanged. Apply this to
every permutation of the triple. Each member is a nonloop by
putting it in a swap, each pair is independent, and the triple
has rank two.

In particular the two graphs in each four-space span all six
coordinate pairs there in the helper. Disjoint coordinate pairs
are independent by taking a triple with one graph. Every perfect
matching A,B,C of coordinate pairs is independent too. Use one
graph D in the four coordinates of B,C. The prefixes A,B,C,D
and A,B,D,C give different binary answers with identical suffix.
The swap forces C to increase rank after A,B.

If two incident pairs ab,ac are independent, their rank-two
closure contains the six pairs in every four-set through a,b,c.
This includes a perfect matching linking a,b,c to the remaining
three vertices, impossible. Otherwise all incident pairs are
parallel, so transitivity contradicts independence of disjoint
pairs. This proves the obstruction, including for attempts that
change the matroid before choosing the fixed helper.

The [plane check](../../scripts/check_binary_rows.py) verifies 1,080
ordered triple prefixes and the perfect matching swaps.

[Lean](../../LinearMatroid/BinaryRows.lean) checks the unit swap,
petal and divisibility arithmetic, and the scalar row-error
recurrence. The constructions and probabilistic proof are written
arguments.
