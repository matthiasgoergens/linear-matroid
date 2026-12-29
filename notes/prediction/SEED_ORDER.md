# When can two approximate bases explain the same local order?

[Prescribed anchors](ANCHOR_BARRIER.md) give a sharp quadratic pool bound
and cubic one-round bound over a field at the minimum anchor count.

The [local list criterion](LOCAL_LIST.md) involves minimising over
orders of a test set A. Here is an equivalent test using subsets and
matroid closure. It also supplies an alternative to sorting A, via
unordered set minima.

Let B,H be proposed bases, and restrict attention to A ⊆ B △ H.
Use the same projections N_B and N_H as before. Assign each element
of A to the projection of the centre it lies **outside**. Thus b in
B is assigned to N_H and h in H to N_B.

When a label arrives in increasing order call it paid if it raises
rank in its assigned projection over the earlier labels. The number
of paid labels in H is the local error of B, and conversely. Both
projections see every arrival, regardless of which one pays.

## Two equivalent tests

Call a nonempty R ⊆ A an obstruction if every x ∈ R raises rank in
its assigned projection over A − R. Use the original projections on
A throughout. Recomputing them on R could change the test.

**Theorem.** Fix S ⊆ A. The following are equivalent.

1. There is an order on A with all paid labels in S.
2. S hits every obstruction.
3. Starting with S, repeatedly add any label spanned by the current
   set in its assigned projection. This reaches A for every choice
   of the next eligible label.

Indeed the cheapest member of each obstruction must be paid, since
its predecessors are a subset of A − R. This proves 1 implies 2.
If the process stops early, the remaining set is an obstruction
disjoint from S, proving 2 implies 3. List the seeds first in any
order, then the subsequent additions. Only seeds can cost anything.
This proves 3 implies 1.

Thus the two centres admit completions with at most k misses each
and the same inspected order exactly when a hitting set exists with
at most k labels on each side. We can enumerate just these seed
sets and run closure, without enumerating the orders. Equivalently
one can search for a small family of obstructions that already rules
out those hitting sets.

## Where comparisons help

Choose a collection of obstructions with no such hitting set. Find
the minimum in each. Each distinct minimum is a paid label. At least
one side therefore has more than k distinct minima, and we discard
the opposite centre. With O(|A|) obstructions this uses expected
O(|A|) comparisons by [set minima](../../THEORY.md#verification-and-sampling),
even if there are quadratically many incidences.

For example 2k+1 disjoint obstructions suffice. More generally give
the obstructions nonnegative weights, with total weight through each
label at most one. Total weight greater than 2k suffices by charging
each obstruction to its minimum. A basic optimum of this finite packing
has at most |A| positive variables. Equivalently, if there are more,
a linear dependence of the incidence vectors allows a weight adjustment
keeping all vertex loads constant. Choose a direction not decreasing
the objective, and continue until a weight vanishes. Every obstruction
is nonempty, so the dependence has both signs.

The common-quotient test in the earlier note illustrates the difference
between the criteria. If both projections have a common quotient Q,
every cocircuit of Q is an obstruction, since each label of a cocircuit
raises rank over its complement. Hitting them all requires spanning Q.
But a high-rank uniform Q may have only large cocircuits, giving poor
fractional packing. In this case the earlier selection test can help.

## Exact price for two systems of parallel pairs

Suppose both projections are direct sums of parallel pairs, each pair
joining one B and one H label. Draw an arrow from each label to its
partner in its assigned projection. Every label has indegree and
outdegree one. An obstruction is exactly a nonempty union of directed
cycles. Indeed a label raises rank over A − R precisely when its
partner is also in R.

If there are c cycles, the minimum possible maximum of the two local
errors is exactly ceil(c/2). Each cycle must get a seed, and we may
choose its seed on either side independently. Thus in this case
packing is exact for the equal budgets, and one minimum query per
cycle suffices whenever a test on A is possible. The binary example
in [the earlier note](LOCAL_LIST.md#why-both-sides-being-exchangeable-is-insufficient)
has one long cycle. Identical pairings on s pairs have s short cycles.

The remaining problem is choosing A. A collection of disjoint
obstructions found in *different* projections cannot simply be pooled.
The rank tests would have to remain valid when A is enlarged.

## Checks

[SeedOrder.lean](../../LinearMatroid/SeedOrder.lean) proves the hitting
necessity and constructive extension from any legal partial run,
and checks the decreasing-cost condition and penalty identity for
the matroid tests. Its abstract order theorem uses a single test
that may depend on the label, so the two projections can be combined
by disjunction. The packing and cycle arguments are written proofs.
[scripts/check_seed_order.py](../../scripts/check_seed_order.py) compares all three tests
on 122,472 choices of binary representation, inspected subset and
seed set, including every invertible three-by-three binary matrix.
