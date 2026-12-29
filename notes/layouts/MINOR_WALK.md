# Sparse predictions along a branching tree of minor updates

[Ordinary prefix interpolation](SPARSE_HISTORY.md) only inserts
labels. Here a label may switch arbitrarily and repeatedly among
free, contracted and deleted. The schedule can branch. No alignment
with the matroid or representability is needed.

**Theorem (written proof).** Use one matroid on n labels, one strict
weight order and a public offline tree with q edges. Each vertex v
specifies a minor by assigning the three statuses above to the labels.
An edge changes at most one status. Give the exact free optimum at
the root. At every other vertex give any predicted basis missing
kᵥ members of the free optimum. Then **all** the unordered minimum
bases can be found exactly using expected

    O(n + q + ∑ᵥ log₂(1+kᵥ))

comparisons on every input. No error bounds are needed. Count only
weight comparisons. In particular a bounded geometric mean of
1+kᵥ suffices for linear cost in n+q. The algorithm may use expensive
unweighted searches. Arbitrary predicted subsets work with symmetric
difference in place of kᵥ by first choosing nearest bases. Solve
the root separately if needed. The empty release has a free answer.

For example start with a basis, contract the unreleased winners and
delete the unreleased outsiders. Release elements or take back
releases in any order, branching from any earlier version. Predict
the original basis on each free set. The result charges the logarithm
of one plus the actual number of winning outsiders at each version.
Different versions may instead have completely unrelated forecasts.
This use of a tree specifies **unit updates**. Two adjacent nodes in
a [future split tree](../general/FUTURE_TREES.md) may differ on
many labels. Expanding those edges can be costly, and the public
tree there is chosen adaptively. This theorem does not remove those
two obstacles.

## One anchor serves a connected region

Take a connected region of m edges with one solved vertex anywhere
in it. Write D for the labels changed on these edges, so |D| ≤ m.
Apply all constant contractions and deletions. Let P be the remaining
labels outside D, free throughout the region. On P find two bases

* U by deleting D,
* F by contracting D.

At every vertex in the region its selected set on P lies between
F and U by inclusion. Indeed the conditioning set in a greedy test
of an old label consists of its cheaper predecessors in P and some
subset of D. The extremes give the two tests by diminishing returns.
Moreover

    |U − F| = r(P) + r(D) − r(P ∪ D) ≤ |D|.

The ranks here are after the constant operations. This extends the
[interval sandwich](RELEASE_BATCH.md#compress-one-interval) to
arbitrary branching and even dependent contraction sets.

The crucial extra observation is that the anchor's winners on P
predict **both** extremes with combined symmetric difference at
most m. Once all regions are chosen, run all the extreme requests
in **one** [uneven batch](../batches/BATCH_CORRECTION.md#a-second-bound-for-uneven-error-counts).
That result charges O(n) once and O(k(1+log₂ log₂(2+k))³) per
request of error k. Thus the total cost is at most

    O(n + ∑ regions m log₂(2+m)).

Inside each region sort only D ∪ (U − F), at most 2m labels.
Contract F and delete P − U in each query, applying the specified
statuses in D. All these fixed decisions agree with the local
optimum, so greedy in the remaining order and lifting recovers it.
Repeated labels, changing ranks and variable frozen statuses cause
no extra comparisons. This finishes the interpolation at the same
cost. In particular we need just **one** solved vertex, with no
requirement that it precede the other queries.

## Buy anchors before deciding where to interpolate

Give each edge the token of its child vertex in the original rooted
tree. Build a binary hierarchy of connected edge clusters, splitting
m ≥ 2 edges into two parts each with between m/3 and 2m/3 edges.
For instance take a vertex centroid. Its incident branches including
their attachment edges each have size at most floor((m+1)/2),
hence at most 2m/3. Start with the largest and add branches until
reaching m/3. If more than one was needed, each added less than
m/3. The two parts share the centroid but their tokens are disjoint.

For each cluster independently choose a uniform token in it and
request its prediction with cap floor(m^(1/4)). Run these tests
together by [capped batch correction](../batches/CAPPED_BATCH.md).
The sum of squared caps including the unit overhead is O(q).
Indeed distribute O(√m) over the m tokens. Along each token path
the inverse square roots sum geometrically. Thus this step costs
expected O(n log₂(2+q/n)) = O(n+q). Success gives the exact answer,
and failure means exactly that the forecast missed more than the cap.

Starting at the top with the supplied root answer, descend into both
children whenever **both** have some solved token in them. Otherwise
interpolate the entire current region with its available anchor.
At singleton edges interpolate directly. Every chosen region has
an anchor, and the chosen regions partition the edges. Return
answers for the tokens and keep the root.

## Why very bad predictions stay local

Call a cluster failed if its own random test failed. In a nonsingleton
region where we stopped, one child has no solved token. All tests
in that child's subtree therefore failed. For a cluster of size a,
the sum of descendant sizes including itself is at least

    a (1 + floor(log₃ a)).

Each of the first floor(log₃ a) splits on any path is available
because children have at least one third of the edges. The all-failed
child has a ≥ m/3, so its subtree pays Ω(m log₂(2+m)). These bills
are disjoint. Singleton regions cost O(q) in total.

For each cluster its expected failed volume equals exactly the
number of its tokens with kᵥ > floor(m^(1/4)). A token qualifies
only at m < kᵥ⁴, which happens at O(log₂(1+kᵥ)) clusters on its
geometrically growing path. Sum over tokens. The algorithm is exact
on every draw. Use fresh randomness for the final uneven batch.

## Tightness and scope

Take disjoint uniform rank-K matroids on 2K labels each. In one
group contract K public basis labels and leave K candidates free.
Release the contracted labels one at a time, with all of them
dearer than all candidates. The successive answers give the first
1 through K candidates in order. For many groups, branch from the
common initial state, using one path per group. The root free
answer is empty. Predict the released public labels. Errors on each
path are 1 through K. For K ≥ 2, independent uniform candidate
orders force Ω(log₂(K!)) comparisons per group by prefix coding,
matching the sum of logarithms. This is a history lower bound.
The final optimum on each path is fixed.

[Lean](../../LinearMatroid/MinorWalk.lean) checks the rank sandwich
and combined error at an arbitrary anchor, split arithmetic, the
two-child failure charge and the descendant volume inequality.
The centroid construction, batching and expected cost argument
are written proofs. The [audit](../../scripts/check_minor_walk.py)
uses direct greedy scans in place of batch subroutines. It exercises
all six status transitions, paths, stars and branching updates
on binary and Vámos examples.

[Block walks](BLOCK_WALK.md) price whole splits and merges by cut
load and prepare for arbitrary adaptive unions from a single anchor.
