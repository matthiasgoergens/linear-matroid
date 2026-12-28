# Choosing safe caps on a branching quota tree

Fix a tree with every label assigned to exactly one node. We want
as many guaranteed winners as possible in a single solve, using
any upper quotas on this tree chosen before seeing the weights.
[scripts/branch_quota.py](../../scripts/branch_quota.py) finds optimal caps with exponential
unweighted work. The actual solve then takes [35n comparisons](DIRECT.md).
The [lower bound](../interleavings/BRANCH_BARRIER.md) shows why more is needed for
arbitrary matroids.

## The exact circuit test

For each original circuit C, feed just its labels through the tree.
At node v let fᵥ be the number of direct circuit labels plus the sum
of the capped outputs of the children. Send min(fᵥ,qᵥ) upward.
The root output is the rank of C in the quota matroid.

**For every x in C, some node on its path to the root must have
fᵥ > qᵥ.** This is necessary and sufficient. Removing x decreases
the count by one up to the first strict overflow, at which point
the difference disappears permanently. Without overflow the rank
drops by one. Thus the test says every original circuit is cyclic
in the quota matroid, which is exactly [safety](../structure/CIRCUIT_QUOTA.md).
An offending label placed last in a circuit-first order demonstrates
the error.

## Why shortest paths alone no longer work

Take U(3,4) on a,b,c,d plus two coloops e,f. A root owns e,f
directly with two children owning a,b and c,d. In child, child,
root order, **(1,1,4)** and **(2,1,2)** are both safe. The only
circuit is abcd. In the first vector both children overflow. In
the second the root overflows. A normalised vector dominating both
has first child cap 2 and root cap at least 4. No node on the path
from a overflows. Thus no greatest vector exists.

The tradeoff even occurs between optimal solutions. Add a new root
owning five new labels directly, forming a disjoint U(4,5) in the
original matroid. Cap the new root at 4 in both solutions. Its own
five-element circuit forces this upper bound. Both solutions now
have optimal rank four and the old obstruction persists.

## Exact search

Normalise caps by computing subtree ranks bottom up on all labels,
then limiting each child by its parent's normalised cap top down.
These are precisely the ranks of the subtree label sets in the whole
quota matroid, since a subtree alone only encounters ancestor caps.
This preserves feasibility of every independent set and is monotone
in the input caps.

Start with all caps unrestricted and normalise. At each candidate
q we only search for normalised solutions at most q coordinatewise.

* A passed test gives the best rank under these bounds.
* For a failure at C,x, branch over the nodes v on x's path. In
  branch v lower the cap to fᵥ−1 and normalise again. Skip negative
  bounds. Every branch strictly decreases some cap, since the path
  had no overflow.
* Any safe vector below q has a strict overflow somewhere on that
  path. Its inflows are at most the current inflows by monotonicity,
  so the corresponding branch retains it. Normalisation retains it
  too since it was already normalised.

This proves termination and optimality. Cache repeated vectors and
prune whenever the root cap cannot improve the incumbent. The
all-zero vector starts as a feasible solution.

[QuotaCut.lean](../../LinearMatroid/QuotaCut.lean) checks the path criterion
and the branch inequality. The tree normalisation and search proof
are written here. Run `python3 -B scripts/check_branch_quota.py` to compare
the optimiser on the three-node tree above with exhaustive search
over all 32 normalised vectors for all 2,053 labelled rank-three
matroids on six elements. The independent oracle checks every
single-label rank marginal. It also checks the six-label obstruction.
