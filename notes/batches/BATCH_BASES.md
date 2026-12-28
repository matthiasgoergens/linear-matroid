# Many matroids on one set of keys

[One joint forest](JOINT_FOREST.md) gives O(n log log n + h)
expected comparisons for any batch of unordered bases or submodular
greedy increments with an h-bit description of the joint answer.

[Batch correction](BATCH_CORRECTION.md) replaces ranks by the actual
numbers of mistakes in supplied bases for unordered answers.

[Reporting groups](GROUP_REPORT.md) gives a linear filter and an
alternative bound for unordered answers using total rank times
a squared double logarithm.

Let n ≥ 1 labels have one unknown strict weight order. Given **any**
finite list of matroids on these labels, of ranks r_i, put

    Q = Σ_i r_i².

**Theorem (written proof).** We can find every minimum basis, even
in sorted order within each answer, in

    O(n log₂(2 + Q/n))

expected comparisons on each input. We may always cap this by sorting
the n keys. Structural operations are free. Matroids on subsets are
allowed by making the absent labels loops. For unordered answers one
may replace each rank by the smaller of rank and corank on its own
subset, batching reversed duals separately.

This includes batched set minima, and also gives linear comparisons
for arbitrary overlapping matroid requests with Q = O(n). A second
consequence is a sharp bound for [all nearby minor histories](#minor-histories).

## One common sample

We use the [few-surprises graph bound](BUCKET_GRAPH.md).
Given guessed directions on a graph on m keys, learning every direction
costs O(m log₂(2 + W/m)) expected comparisons on every order with W
wrong edges. W need not be known. The guarantee applies conditionally
to any fixed graph and guesses with fresh coins. In particular a
graph of e edges costs O(m log₂(2 + e/m)).

At a call on m > 1 remaining labels:

1. Take one fair independent coin per label and recursively solve
   **all** restrictions to the sampled set S together. Write F_i for
   the sampled greedy basis of row i.
2. Keep F_i. For each x outside S that is unspanned by F_i, keep x
   as well. Otherwise request the comparisons of x with every member
   of its fundamental support in F_i. Guess that x is later in every
   comparison. Issue the union of these requests in one graph call.
   Keep x in row i if at least one guess there was wrong.
3. In one more graph request all pairs inside each row's kept list.
   Scan each list in its now known order to obtain the answers.

Singleton and empty inputs require no comparisons. One can resample
if S is the entire current ground set, to guarantee strict descent.
For analysis count these redraws as dummy levels with zero local
comparisons so that the thinning process remains independent.

### Why the survivors suffice

Call x light in a row if it raises rank over the cheaper sampled
labels of that row. Every true winner is light by predecessor
inclusion. Within S the light elements are exactly F_i. Outside S
the cheaper members of F_i span the cheaper sampled prefix, by greedy.
When F_i spans x, a subset of F_i spans x exactly when it contains
the fundamental support. Thus step 2 keeps precisely the light
labels, including no loops. Restriction to a superset of the true
basis preserves the answer.

### Why two graph calls are cheap

Fix the input order before sampling. Let L_i be the number of light
labels in a row, including the sampled winners. In increasing order,
lightness is decided **before** inspecting that label's coin. Each
sampled light label spends one unit of rank. Hence L_i is dominated
by the waiting time for r_i heads in fresh fair coins, with zero
trials for rank zero. In particular

    E L_i ≤ 2r_i,       E L_i² ≤ 4r_i² + 2r_i.

[Lean](../../LinearMatroid/BatchBases.lean) verifies both bounds directly
by summing over fair coin strings for a rank scan, including truncation.

All guesses on a given edge agree because one endpoint is in S and
one is outside. An error occurs only at a light label in some row
and that label has at most r_i requests in that row. Thus

    E W ≤ E Σ_i r_i L_i ≤ 2Q.

The second graph has at most Σ_i L_i²/2 edges, of expectation at most
3Q. No independence between rows is needed. Conditional application
of the graph bound and then concavity give local expected cost
O(m log₂(2 + Q/m)). The original Q bounds the sum of squared ranks
in every restriction.

At depth j the expected size is at most n/2^j. The cost function
m log₂(2 + Q/m) is increasing and concave, with value zero at zero.
Jensen therefore bounds the total by a constant times

    Σ_{j≥0} (n/2^j) (log₂(2 + Q/n) + j) = O(n log₂(2 + Q/n)).

The graph learner and this composition remain written proofs.

## Minor histories

Suppose the optimum B of one matroid M is given. For each query i
specify a set C_i of b_i labels. For every choice of deleting,
contracting or leaving alone each label of C_i, we can recover the
full optimum on the remaining ground set. This includes every prefix
of every edit script confined to C_i. The comparison cost for all
queries together is

    O(n log₂(2 + Σ_i b_i²/n)).

We need only prepare the two extreme answers for each C = C_i.
Write U = E − C, H for the optimum after deleting C and F for the
optimum after contracting C, both on U.

* H contains B ∩ U by restriction. Contract B ∩ U in the restriction
  to U. Its remaining rank is at most |B ∩ C|. One batch of the theorem
  computes all the missing members of H.
* In the reversed dual, E − B is optimal and deleting C corresponds
  to contracting C in M. The same procedure on the dual gives U − F
  with residual rank at most |C − B|.

By the [interface lemma](../entropy/BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels)
F ⊆ H and |H − F| ≤ |C|. Indeed in any of the requested scans the
predecessors of a surviving outside label include its cheaper U
prefix and at most all of C in addition. Hence all of F win and
all of U − H lose, regardless of which members of C remain.

Request the cliques on C ∪ (H − F) in one graph batch, at most
2 Σ_i b_i² edges overall. For any query variant, take its prescribed
minor, contract F and delete U − H, and use the known order on the
remaining at most 2b_i labels. Add F back. This also answers variants
chosen after seeing earlier answers, provided the sets C_i were
specified up front. Enumerating all variants could cost exponential
structural work.

For at most n scripts of length at most b this is O(n log₂(2+b)).
It matches the [description and checking bound](../entropy/SPARSE_PROJECTIONS.md#computing-and-checking-many-nearby-minors).
Even fixed histories can require Ω(n log b) for b ≥ 2 and 2b ≤ n.
Use floor(n/(2b)) disjoint uniform U(b,2b) blocks with known first
b winners each, and pad with loops. In each block prescribe a script
deleting its b winners in a fixed sequence. The successive additions
sort the b outsiders. Independent uniform outsider permutations force
at least floor(n/(2b)) log₂(b!) comparisons on average, also for
always correct randomised algorithms.

## The gap to arbitrary matroids

For **unordered** answers can Q be replaced by Σ_i r_i? A single
row would then settle the original conjecture. Both costs in this
proof can be quadratic in rank. Even for a uniform row, a light
outsider can precede many sample winners, and the final clique sorts
a list where selection suffices. [Batched selection](BATCH_SELECTION.md)
avoids both costs for uniform rows. Requiring sorted output precludes
the conjectured strengthening already for one free matroid.
