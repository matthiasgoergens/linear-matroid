# The price of keeping subtrees together

**Update.** [Hidden hypercubes](HIDDEN_CUBE.md) extend the obstruction
to all matroid-independent distributions on legal orders.

The [random block theorem](BLOCK_ORDER.md) visits the children of a
single node in uniformly random order. What if we independently flip
a coin at each branch of a binary tree instead?

**Answer.** The worst-case approximation factor is Θ(√h) at parallel
depth h ≥ 1. A stopped random walk gives the guarantee. A transversal
matroid on a hypercube attains this order of growth **for every choice
of the flips**, even with full knowledge of the matroid.

## What is being approximated?

Fix a rank-r matroid and any r-label reference B. A target is a label
outside B. The legal orders are defined by a binary tree on the labels.

* A series node takes the entire left child before the right.
* A parallel node allows any interleaving of its children.

Write h for the maximum number of parallel ancestors of a leaf.
Let b be the maximum number of target winners over legal orders.
This is the worst possible error of B given just these constraints.

Visit whole subtrees depth first, choosing the first child at each
parallel node by an independent fair coin. Let X be the number of
target winners. For every integer K > 0,

    (1 − h/K²) b ≤ (1+K) E X ≤ (1+K) b.                        (1)

Thus K = max(1, ceil √(2h)) suffices for b ≤ 2(1+K) E X.
The experiment uses the tree alone and works simultaneously in
expectation for every matroid and reference. As usual the resulting
order is used to evaluate hypothetical greedy answers, with no
comparisons to the unknown actual order.

This includes laminar prerequisites. Attach each group of targets
after the parallel union of its children and local sources. Require
every source in that subtree to precede those targets. Additional
precedences from descendant targets to ancestor targets preserve
the maximum. Indeed given any legal order, sort just the targets by
the time their last required source arrives, inserting them immediately
at that time, breaking ties descendants first. For each original
prefix ending in a target, all those targets become available by the
same source count. Equivalently keep the source order and move each
target left as far as its requirements permit, using adjacent swaps.
Exchanging two targets preserves their total wins, and moving a
target before a source never decreases the total.

## Why the error accumulates only as a square root

Choose a benchmark order Q attaining b. Delete all targets it rejects.
The benchmark retains its basis. Under every other order the number
of target winners can only decrease on deletion, since source winners
persist and the rank stays fixed. Keep empty branches for the coin
experiment. There are now just b targets.

Start with Q and stably reorder subtrees from the root down. Each node
is contiguous when reached. Condition on the whole prefix before the
node by contracting it. Series nodes need no operation. For a parallel
split into L and R use ranks in this contracted matroid and put

    λ = r(L) + r(R) − r(L ∪ R).

If we put L first, every old L winner survives and every new R winner
was an old R winner. We lose at most r(L) minus the previous L count
in target wins. The other orientation costs at most r(R) minus the
previous R count. Thus the expected loss is at most λ/2.

On a path record +1 for being in the first child, −1 for the second,
only at parallel nodes. Stop reordering under a node as soon as
the absolute running sum reaches K. This is bookkeeping only. Still
generate the full depth-first order. For a fixed target, the chance
of stopping on its path is at most h/K². Indeed the expected square
of the stopped sum increases by at most one per coin, while hitting
the barrier contributes K². Changing everything inside stopped nodes
costs at most the number of targets there, since subsequent rank
tests outside those nodes see the same preceding sets. The expected
additional cost is at most bh/K².

Here is the cancellation that controls all the active splits together.
Let W be the final depth-first basis on the reduced instance, and
write e(x) = 1[x in W] − 1[x in B]. For an active split take the
sum of e over the first child minus its sum over the second.
Conditional on the ancestors, its expectation equals **λ**. Indeed
the first child always fills its rank, the second takes the remaining
seats, and B's two contributions cancel under the fair coin.
The event that we are still active uses only earlier coins.

Sum over active splits, then interchange sums. Each label contributes
e(x) times its stopped path sum, of magnitude at most K |e(x)|.
As both sets have size r, the sum of |e(x)| is twice the target
count. Thus all expected stable split losses together are at most
K times the expected final target count. Add the stopped-node cost
and restore the deleted targets to obtain (1).

## Even choosing every orientation optimally can fail

Let h be positive and even. Use the binary strings of length h as
vertices of the hypercube, with an edge for each single-bit flip.
At each vertex put h labels, half sources in B followed by half
targets. A label can take any one incident edge as its slot. Sets
matchable to distinct slots are independent in this transversal
matroid. The source labels form a basis. Orient each even-degree
component along an Euler tour and assign each vertex its outgoing
edges. There are h 2^(h−1) slots.

Make a binary tree by successive bit prefixes, with parallel nodes
and one chain of h labels at each vertex. The legal orders allow
arbitrary interleavings of these chains. If we finish a set of
vertices, its rank is the number of edges touching them. Every
such edge can be assigned to an endpoint there, with enough labels
to hold all incident edges. At the next whole vertex v the rank gain
is therefore the number j of neighbours still unvisited. The first
j labels win, giving max(j−h/2,0) targets.

Visit all even-parity vertices first. They all gain h and the rest
gain zero, so this gives b = h 2^(h−2). No legal order does better.
At any vertex where a target wins all h/2 sources have won, since
the labels have identical slot options and a rejection persists.
There are consequently at least as many source wins as target wins.

In **every** depth-first order, the neighbour flipping bit i is
later precisely when v followed the first child at level i. Every
sequence of first/second choices occurs once, whatever orientations
were chosen. Exactly binom(h,j) vertices gain j. Summing gives

    X = Σ_{j>h/2} (j−h/2) binom(h,j)
      = (h/4) binom(h,h/2),
    X/b = binom(h,h/2)/2^h ~ √(2/(πh)).

The sum telescopes by writing its summands as h/2 times the
difference of adjacent binomial coefficients of order h−1.
This also works with nonempty target groups at internal nodes if
desired. At each such node add a target parallel to a descendant
source and require all descendant sources first. The added targets
always lose and cannot affect later decisions.

For these vertex chains we could simply flatten the parallel nodes
and use a uniform permutation of vertices, recovering a constant.
The obstruction concerns **keeping the prescribed subtrees together**.
It is no comparison lower bound for optimising a transversal matroid.

## Verification and use

[DepthFirst.lean](../../LinearMatroid/DepthFirst.lean) checks the rank
inequality for a stable split and a recursive version of the stopped
argument. With a common denominator cleared, the induction uses
remaining depth h, path sum z, target population d, benchmark count
q, mean final count x and rank minus reference occupancy g. It proves

    2 K² q ≤ K² [2x + K(2x−g) − zg] + 2(z²+h)d.

At the root q=d=b and g=z=0. The Lean theorem assumes a tree of
counts satisfying the split and averaging identities. The translation
from legal orders, initial deletion and hypercube proof are written
arguments. Run `python3 -B scripts/check_depth_first.py` for independent
augmenting-path scans on the cube, exhaustive through h=4.

For bounded parallel depth, small mean error on this experiment is
a sufficient stopping test for [prediction repair](../repair/PREDICT.md).
For unbounded depth, a useful preparation may need to interleave
several branches. The same problem remains for more general
precedence relations that cannot be expressed by this tree.
