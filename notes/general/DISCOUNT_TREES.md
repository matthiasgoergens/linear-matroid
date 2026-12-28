# Stop a prediction at a frontier of minors

Can we change tactics after seeing which splits the comparisons
actually produce? [Packed prediction](PACKED_FUTURE.md) previously
priced the most expensive legal continuation, even when we wanted
only the first few splits.

**Frontier theorem (written proof).** Fix B ≥ 1, a public packing
policy and a strict input order on n labels. In one deterministic
pass we may expand pending nodes in any public order, using the
split rule below. Stop at any node boundary after active visits of
total size V ≤ Bn. The comparison cost so far is

    O(n + V log₂(2B)).

The output is a list of disjoint pending minors and a lifting rule.
Choose *any* basis in each pending minor. The lifted basis misses
at most

    n/96 + ∑ local misses

of the original winners. Local misses are relative to the true
optimum of each pending minor. The guarantee holds simultaneously
at all these boundaries, even for a stopping rule based on earlier
comparisons. We need no bound on the cost of completing the tree.
Unweighted computation is free.

For example, sort small leaves as soon as they appear and leave
the hard subproblems pending. We can switch to an unrelated method
on any of them. Their solutions need not agree with any forecast.
Stopping at the root also qualifies and by itself gains nothing.

## A price with a local charge

Use the [same menus and fixed steps](PACKED_FUTURE.md#the-search-tree).
Take c = ceil(log₂(16B)), p = 2^(−c). At leaves set P = 0 and at
fixed steps sum child prices. At an active node of size m compute

    k = ceil(6pm),                   u(S) = ∑ P(child) over S's children,
    W = ∑ over legal splits S of 2^u(S),
    P = max(0, floor(log₂ W) − k).

All values needed for this recursion are unweighted. Use hidden
proposal mass 2^(−1−d(S)) with d(S) = P+k−u(S). Indeed
2^u(S) ≤ W < 2^(P+k+1), so d(S) ≥ 0 and the masses fit.
As before minimise u(U)+A e(U) publicly, A = 65536c. The new
prices alter both the search proposals and the public objective.

Why truncate at zero? The potential of an unfinished task must be
safe to discard. Subtracting a charge without this floor could
leave a negative balance on a large unvisited subtree.

## Bounding the initial price

At an active node

    2^P ≤ 1 + 2^(−k) W.

Expand this inequality recursively. The 1 allows a stop at that
node. Thus 2^P(root) is bounded by the sum over **pruned** legal
trees D of 2^(−K(D)), with K the sum of k over expanded active
nodes only. At fixed steps the product rule is exact.

Use [the packing code](PACKED_FUTURE.md#why-the-tree-count-still-fits)
on each such tree, writing V(D) for its own expanded volume.
At a stop lift an arbitrary basis and return the empty forest.
An expanded ancestor still completes each of its own parts to a
tree. Its degree decoding therefore works unchanged. At each active
node reached, send one bit before decoding that node to indicate
stop or expand. Even counting stops there are at most n/512 such
nodes by the per-stage size bound. The decoder knows when to read
these bits from the state, in fixed traversal order independent of
the order used to run the predictor.

The root mask and degrees cost ≤ 4n bits, trigger mask ≤ n and
trigger order ≤ 3n. There are at most 3n depth fields. Their
depths sum to at most 3V(D) by distinct edge ownership and removal
of triggers. Using masses p(1−p)^i costs at most 3cn+6pV(D)
since −log₂(1−p) ≤ 2p. Hence the code cost is at most

    (9+3c)n + K(D).

The descriptions decode uniquely and have total mass at most one.
Summing the lower bounds on their masses gives P(root) ≤ (9+3c)n.
In particular remote continuations of enormous volume cannot inflate
the starting bill.

## Every prefix of the run

Keep a common weighted population and a restricted chain for each
pending task as in [the packed pass](PACKED_FUTURE.md#one-pass-and-the-error-budget).
Choose the next task from public information only. Each record
retains its masks and inherited positions for pending siblings.
Do not update a mask until the task is reached. In particular no
future proposals are needed for a stopped task.

Let Z be total pending price, X total hidden drops, F public loss
including forced loss Q, T hidden triggers and R exceptional rows.
At an active step with hidden split S and i exceptional rows and
s hidden triggers, the public choice gives

    d(S) + A e(U) + u(U) ≤ P + k + A(i+s).

Sum, charging fixed loss on both sides at fixed steps, to obtain

    Z + X + A F ≤ P(root) + K + A(R+T+Q).

Here K ≤ 6pV+n/512 ≤ n, so P(root)+K ≤ 32cn. The population
bound uses only visited rows. Initial cut gaps cost ≤ cT+4pV,
online splits ≤ 6n+2T, and row growth ≤ 4pV. Together with the
root mask, proposal bits and mask updates this gives, as before,

    131072 c R ≤ 64cn + X + cJ,
    J ≤ 2F,       256(T+Q) ≤ n.

A chain member inherited from a previous visit already has an exact
position. Only omitted labels need the two searches. No further
reward is required for an inherited member. The flip estimate
compares true masks along visited paths, ending at the last update.
Discard Z ≥ 0 and substitute to get 96F ≤ n. Each public split
lifts with at most its charged loss plus child misses. Induction
from the frontier proves the stated guarantee.

## A quarter suffices

[Testing hidden partitions](HIDDEN_CUTS.md) also allows progress
from dispersion of child rank fractions when no labels retire.

Here is a sufficient condition for linear comparisons. Suppose for
a uniform constant B, on every input to every required minor we can
use the pass within Bn active volume and leave **at most 3n/4
pending labels**. Count removed labels and solved leaves as finished.
We may also finish other disjoint tasks by exact algorithms within
a total linear comparison budget. The condition concerns the
actual public splits. It allows other legal trees to be arbitrarily
expensive.

Restart independently on the pending minors, resetting prices and
chains and freely reversing polarity on each restart. Complementing
a dual basis preserves the miss count. The sum of input sizes over
all rounds is at most 4n, so total misses are at most n/24.
[Square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
now gives exact expected linear comparisons. The same calculation
works for conditional expected shrinkage by summing expected sizes.

There is also an unconditional adaptive version. Try B = 1,2,4,…
from scratch until the quarter test passes, aborting before the
next visit would exceed budget. Recompute the prices each time.
If the first successful scale is b, all trials together cost
O(nb log₂(2b)) on that call. Success need not be monotone. By
B ≥ max(1,2h) a full traversal fits for packing depth h. Thus
the worst-case comparison bound remains unchanged. The open step
is to force the quarter test at bounded scale in general.

## Formal scope

[DiscountTrees.lean](../../LinearMatroid/DiscountTrees.lean) checks
the integer menu inequalities, the stop envelope, telescoping with
pending price, error absorption and the geometric restart account.
The pruned forest encoding, population construction, lifting and
existence of good stopping policies are outside these Lean proofs.
