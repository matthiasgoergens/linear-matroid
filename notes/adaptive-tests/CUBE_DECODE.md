# Reading the hidden splits with comparisons

The [guarded cubes](GUARDED_CUBES.md) hide a matching down a tree.
Rather than look for partners, ask which coordinates decide comparisons.
This recovers a useful order even when the moves are adversarial.

**Result.** Take the public labels and dimension schedule of that construction
with R splits. Allow arbitrary choices at each node of both the surviving
coordinates and the priority order of the fixed coordinates. Allow either
terminal convention there, with arbitrary middle bits for prediction.
Move h individual labels anywhere in the reference order. Neither h,
the tree, the moves nor the bits are supplied. Fix the input before
the algorithm's coins.

* In R+1 batches and O(n) comparisons we can propose an order at
  expected deletion distance at most 70h. Greedy on it misses at most
  70h winners in expectation for **any** matroid on the labels.
* In the same batch and comparison bounds we can instead **certify**
  all but O(h) memberships in expectation against all consistent
  orders. This leaves an exact minor to solve. The number of undecided
  labels is observable and there is no probability of a false certificate.
* For prediction with terminal dimension one, R batches suffice at cost
  O(n d_{R−1}). For the fixed-R schedule of the lower bound this is
  O_R(n log⁽ᴿ⁾ n).

Thus with sufficiently small total guard probability, linear comparisons
in log* n + O(1) batches suffice on the two hard distributions. The
fixed-round prediction bound also matches the lower bound on its own
family. These upper bounds exploit the order promise. They do not
apply to arbitrary orders on the same binary matroid.

## One batch per split

Write N = 2^D for a parent’s number of indices, each with labels a,b.
The next dimension k is known. For coordinates i,j still present, take
a uniformly random setting of the other D−2 bits. Compare the two
a-labels with bits (1,0) and (0,1). Award the contest to the coordinate
whose 1 occurs on the **later** label.

In the reference order a fixed coordinate beats every surviving one.
Between two fixed coordinates the higher priority one wins. No rule
is needed between surviving coordinates. Thus by number of victories
the first D−k coordinates give the fixed ones in exact priority order.
Even the last fixed coordinate scores k, while a survivor can score
at most k−1. Break ties arbitrarily and always take exactly k survivors,
so even a failed node has the prescribed shape.

Use majority of 2s−1 independent probes per contest with s=3D+5.
If the entire face of possible probes is smaller, use it once, breaking
ties arbitrarily. All nodes of a level run simultaneously. The total
cost divided by n is bounded by a constant times

    Σ_{D≥2} D³ / 2^D,

since dimensions strictly decrease. For prediction, once the final
coordinate is known, compare a_S with b_T in each terminal edge S ⊂ T
to fill in the permutation. To save this last batch, ask the same
question for **all** cube edges in each last parent alongside its contests.
There are D 2^(D−1) such edges per parent. For the lexicographic
terminal convention no terminal comparisons are needed.

## Damage accounting

Charge an index if either label moved. Let m ≤ h be their total number.
Work on the true tree and preassign independent coins to every possible
node. Up to the first failure on a path the tests are exactly those
for the true nodes. At a true node let q be the charged fraction.

Discard the first nodes with q > 1/32 on each path, for analysis only.
They are disjoint and contain at most 32m indices in total. At a lighter
node each required contest has bad-probe probability at most 4q,
because its 2^(D−2) possible probes have disjoint endpoints. The
complete-face variant is always correct there. Otherwise a wrong
majority needs some s specified bad trials, so its probability is
at most 4^s (4q)^s. Union over all required contests gives

    D² (16q)^(3D+5) ≤ q 2^(−D).

Discard a whole node at the first such failure. Summing expected
discarded indices over true light nodes of dimension D costs at most
m 2^(−D), since each charge lies in at most one such node. Total
expected discards so far are at most 33m. Finally discard both
indices of any terminal edge touching a charge, or just charged
indices for lexicographic leaves. This costs at most 2m more.

Outside these discards every separating split is correct and the
terminal orders agree. Removing both labels of each discarded index
gives a common subsequence, proving the 70h bound.

For completeness, if two orders agree off u labels, the winners on
common labels in either order are subsets of the greedy basis on the
common subsequence, by diminishing returns. If the second basis takes
v exceptional labels it loses at most v common winners, since full rank
is at least common rank. The first basis can have at most u−v exceptional
winners absent from the second. Hence at most u misses.

## Turning guesses into certificates in one batch

Here is a useful independent reduction for **any** proposed permutation.
Draw a fresh random graph on its positions using Buchin, Har-Peled and
Olah, [Sometimes Reliable Spanners of Almost Linear Size, Theorem 3.9](https://arxiv.org/pdf/1912.01547#page=10),
with fixed reliability parameter θ in (0,1/2). Compare every edge.
Keep the edges that agree with the proposal and take a longest directed
path. This is a certified chain.

Indeed, condition on the input and proposal and fix an unknown deletion
set of size u witnessing agreement. This is an oblivious attack on the
fresh graph. After those vertices fail, all but at most (1+θ)u vertices
in expectation belong to a set whose every pair is joined by a monotone
path avoiding the failures. Every edge of each such path agrees with
the proposal. Concatenate paths between consecutive members to see
that the computed chain is at least as long. We never need to identify
the attack. The graph has O(n) edges.

To fit the stated R+1 batches, before the last batch use either guess
for each terminal middle bit. Construct the graph on **positions**.
For each edge ask all at most four label comparisons possible under
the two endpoint ambiguities, together with all middle comparisons.
Afterwards read the graph answers for the decoded order. The decoded
order ignores the graph coins, as required by the conditioning argument.

If the chain omits w labels, run greedy on it with the omissions first
deleted and then contracted. A winner after contraction always wins,
and a loser after deletion always loses. The two answers are nested
and their ranks differ by at most w. Together with the omissions this
leaves at most 2w undecided labels, as in [bucket advice](../entropy/BUCKET_ADVICE.md).
Thus the expected residual size is at most 140(1+θ)h. All these
certificates use only transitivity and the matroid, even off promise.

## Checks and scope

[Lean](../../LinearMatroid/CubeDecode.lean) proves the contest threshold,
fault counting, the numerical tail inequality and the final misses
arithmetic. The probabilistic argument, recursive decoding, use of
the spanner theorem and matroid reduction above are paper proofs.
The [Python decoder](../../scripts/explore_cube_decode.py) implements both prediction
schedules through a batch interface, without the spanner step.
