# An uncertain pivot can be expensive to learn

The [posterior conjecture](POSTERIOR.md) lets the algorithm choose
what to learn. That freedom matters. Even on a simple graph with
two disjoint spanning trees partitioning its edges, one pivot with
maximum membership variance can be a poor choice for every adaptive
experiment restricted to comparisons involving it.

## Statement

For every m ≥ 2 there is a connected graphic matroid on 6m labels
and a distribution of strict orders with every membership probability
in [1/4,3/4]. One label y has probability 1/2. Write C for expected
comparisons and gain for expected squared movement of the vector of
membership probabilities, summed over all labels.

* If every comparison uses y, gain is at most 2C/m.
* Even allowing unrestricted comparisons, the contribution of y alone
  is at most C/(2m). Predicting its membership with success 1/2 + δ
  requires C ≥ mδ.
* A single comparison elsewhere has gain at least 1/8.

These are distributional bounds, even with private randomisation.
They rule out a positive uniform rate for **every prescribed uncertain
pivot**. They leave open a rate guarantee for a suitably chosen pivot.

## Graph and order

Chain together m blocks, identifying the right terminal t of each
block with the left terminal s of the next. Each block is a complete
graph on s,a,b,t, except that block zero lacks ab. Add a shortcut y
from the first s to the final t. The graph has 3m+1 vertices. It is
simple, and the matroid is connected since every block edge lies on a
cycle with y. In a full block the two paths

    s-a-b-t        b-s-t-a

partition the edges. Use all the second paths for one spanning tree.
The first paths in the other tree lose ab in block zero, and y joins
the resulting two components.

Choose independently in each block a fair random one of its two paths.
In block zero repair a chosen first path by adding one uniformly random
edge of the second path. Any of its three edges joins the two pieces.
Put the chosen local tree first in its block, ties in presentation
settled by a fixed edge list. Shuffle whole blocks uniformly, independently
of the trees. A final fair coin puts y either last (null state) or just
before the last block (hidden state i when that block is i).

In the null state the chosen trees give the minimum spanning tree.
In state i the earlier blocks are unchanged. The shortcut joins the
two sides before block i is processed, so exactly one edge of the
chosen tree there is lost, the last on its s-to-t path. The remaining
block edges are redundant. Each ordinary edge therefore starts with
membership probability 1/2 or 2/3 and loses at most 1/(2m). The
shortcut wins exactly in the hidden states.

## An adaptive search

Comparing y with an edge in block i tests exactly whether the state
is i. Conditional on the algorithm's coins, let d be the number of
distinct blocks tested along the null path. No other state outside
those d can leave the path. A hit therefore has probability d/(2m),
while the null path alone contributes at least d/2 to expected cost.

The conditional mean basis vectors for the m+1 states have squared
diameter at most two. Indeed relative to the null mean, state i adds
one at y and subtracts a probability vector on block i. Between two
hidden states the y coordinates cancel. A conditional mean over any
mixture of states lies in the same convex hull. The tested outcomes
carry no further information about local tree choices.

Centre the posterior vectors at the mean for the no-hit leaf. Expected
squared distance to that centre bounds gain from above, since the prior
mean minimises expected squared distance. Only hits contribute and each
contributes at most two. Thus gain ≤ d/m ≤ 2C/m. For a matching order of
magnitude compare y once with a fixed block. A hit alone contributes
1/(8m) to gain in the y coordinate.

## Even with arbitrary comparisons

A naive coupling that inserts y before the last block is awkward.
The algorithm can actively seek the last block. Instead draw the null
order and an **independent** uniform block I. Move block I to the end,
preserving the order of the others, and put y immediately before I.
This has exactly the hidden law. Use the same algorithm coins.

For each comparison on the null path at most one choice of I can
change the answer. For a comparison involving y it is the other edge's
block. For two ordinary edges in distinct blocks it is the earlier
block. Within a block nothing changes. Until the first change the
algorithm follows the null path. The union bound conditional on that
path gives a total variation distance between transcript laws of at most

    E[cost | null]/m ≤ 2C/m.

With equal priors the advantage in predicting the state bit is at most
half this distance. The expected absolute change of its posterior from
1/2 equals the best such advantage. Squared change is at most half
absolute change, giving the second claim. Including the private coins
in the transcript is harmless.

## A better comparison

In a full block compare an edge from the first path to an edge from
the second. This reveals which local tree was chosen. The earlier
edge wins unless possibly the block is the hidden one. The later
edge never wins. For each of these two edges the conditional means
given the fair comparison differ by at least 1−1/(2m), since the state
is independent of the local choice. Hence gain is at least
(1−1/(2m))²/2, more than the stated 1/8.

## Checks

[HiddenPivot.lean](../../LinearMatroid/HiddenPivot.lean) checks the adaptive
equality-search transcript, the one-exception-per-comparison cover
for arbitrary adaptive trees, centring and
probability inequalities and rate accounting. The graphic construction,
coupling and probability arguments are written proofs.
[scripts/check_hidden_pivot.py](../../scripts/check_hidden_pivot.py) enumerates the distribution
for m = 2 through 5 using binary graphic columns, checks the two trees,
the conditional exchange, the membership bounds and every subset of
blocks queried on the null path. Run with Python 3.
