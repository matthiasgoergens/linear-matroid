# Combining local chains with shared deletion

[Testing a gate first](GATE_TAIL.md#also-allowing-sorted-lists) permits
one extra unrestricted set per claim alongside the sorted lists and
sparse blocks.

The [binary hierarchy](../trees/TREE_ESCAPE.md) has many nested deletion sets.
The same label would be charged on every level. Yet for a fixed
target, only a few chains may be needed to handle the most expensive
endpoints. The chains can be different for every target.

**Theorem.** Use sound feasible win claims of length at most d
on a linear transcript P, with d constant. Mark each occurrence of
an endpoint as local or shared. Assume the following two conditions.

* For each target x, the union of all its local endpoints is covered
  by at most b known chains, for constant b. We can learn these
  chains in a common expected linear preparation. They need only
  be sorted after that preparation.
* The shared endpoints alone meet the incidence hypothesis of
  [cone deletion](CONE_DELETION.md) or [endpoint binning](CONE_BINS.md)
  on the **original** reachability relation. Use the same error
  allowance ε as in those results.

Then in expected linear comparisons we can return a set with at
most εn losers that omits at most εn winners with true listed claims,
on every order. As before this gives the noisy reduction if a
positive fraction of winners can be covered on each required input.
The claims can be arbitrary mixtures of local and shared endpoints,
and the same label may play both roles.

## The proof

In the analysis at a losing x take the greatest actually cheap key
of each of its local chains that has one. These at most b keys hit
all claims having any cheap local occurrence. We never locate these
keys in the algorithm. The remaining claims have only shared cheap
occurrences. Each must have at least one since x loses.

Apply the shared deletion proof to those remaining claims at each x.
In the hypothetical completion certifying a win we still exclude
the original upsets of **all** endpoints. But a dear endpoint has
no cheap successor, so deletion of the shared cheap upsets alone
suffices for promotion. All chosen mark lists and packings in that
proof can depend on x and the actual order. Only the random deletion
has to be common. We obtain the same bound on losers without a small
blocker for their remaining claims.

Append the b local keys to the resulting blocker. Run
[fractional search](FRACTIONAL_CLAIMS.md) on the whole augmented
transcript, using the original claims and increasing the blocker
budget by b. The search need not distinguish roles or know which
claims remained. In particular one should not first binary-search
every target on its own lists.

## Paying for the chains

Given the lists before the shared preparation, join each pair on
each list in a graph F. It suffices that

    ∑_z log₂(1 + deg_F(z)) = O(n).

An acyclic orientation is determined by the indegrees, so
[graph learning](../entropy/STAR_ENTROPY.md) with a uniform menu of orientations
learns all these comparisons in expected O(n) on each order. Their
answers give all the sorted lists. This can involve a superlinear number of *inferred* comparisons. For the path sweep store only the
comparisons actually asked plus the original P. The order of a
sorted list follows by reachability since every extension of that
comparison transcript gives the same answers.

## An arbitrary number of levels

Take the [tree transcript](../trees/TREE_ESCAPE.md) of arity and height t,
but now allow **any matroid** on those labels and **any order**
extending the transcript. Use arbitrary sound short claims at each
target. Allow all labels except the internal tree markers and tier
markers as shared endpoints. Each such label is a sink in the
transcript, so it costs just one incidence at itself.

The tier markers are already a chain. Suppose at each target the
internal tree markers in its claims lie in at most a constant number
of sibling groups (allow the root as a singleton), at arbitrary
levels. Sort each internal sibling group once. There are O(N/t)
internal markers for N = t^t leaves, so sorting costs
O((N/t) log(2t)) comparisons in total. This proves the theorem
here even if a target lists arbitrary combinations of
leaf endpoints and internal markers. The original two-test example
has an even simpler maximum rule.

In fact the sibling restriction can be dropped if each internal
marker occurs together with at most 2^O(t) other internal markers
in the union of local lists containing it. The displayed degree
bound then applies. The number of queries using one list is immaterial.

[Lean](../../LinearMatroid/LocalBlockers.lean) proves the simultaneous
boundary selection on a list of chains and the residual promotion
implication. The comparison and probability bounds above use the
cited mathematical reductions. We do not know how to obtain the
two conditions and linear coverage universally.
