# How far can repeated price completion reach?

On the [branching example](PRICE_ROUTES.md#a-sharp-obstruction-to-this-description-strategy),
order losers by leaf from left to right, breaking ties within each
leaf. Allow r successive rounds. Each chooses arbitrary row and
column masks, computes the two extremal maps on the **current**
induced graph, and adds all inferred edges to the current graph.
Keep the old edges. Masks are free and can depend on everything,
including the desired matching.

**Theorem.** For any fixed δ in (0,1), even with
r ≤ (1−δ) log₂ h, a menu of Ferrers list families of total length
O(N) per entry still needs Ω(N log h) bits to cover a constant
fraction of every perfect matching. Here h is the number of tree
levels, L = 2^(h−1) and N = hL per side. Equivalently the obstruction
survives Θ(log log N) adaptive rounds. Only the original graph must
be an exchange graph. The lists must use forward edges present
after completion.

This is a limit on a description strategy. It does not imply a
comparison lower bound for matroids. In particular, all winners
can be placed before all losers in this example. Allowing that
extra fact as a certificate would give one list immediately.

## The moves in one round

Ignore isolated selected vertices. For each active row y, f(y)
is its cheapest active neighbour. For each active column x, q(x)
is the most expensive f(y) among active neighbours. On the active
columns allow the following walks, including length zero.

* From f(y) go to any active neighbour of active y.
* From x go to q(x).

Write D for reachability, with no pairs involving inactive columns.
An active row acquires exactly the columns reachable from f(y).
Indeed the two moves implement f(y) → q(x). Conversely, project
each visited column x to q(x). This gives a path of price arcs
because q fixes every f(y). At the end one can go from q(x) to x
using a row attaining q(x). The second move matters since q(x)
need not itself be a neighbour of y.

## A protected right turn

A word W is the relational composition of any subsequence of the
rounds' D relations, in time order. Include the identity. Use W(S)
for all outputs starting in S. These relations are defined globally
on the actual run, even when applied to a small subtree.

Before round t, for each of its 2^(t−1) previous words, consider
the following yes/no test on a subtree S, identified with its columns.

    Does W(S) contain an active column of round t in S?

A yes persists on passing to a larger subtree. Intermediate visits
may be anywhere. Call a right child C protected if in every test
over the whole run, a yes at C implies a yes at its left sibling.
Write P for their parent. Rows located in C are internal.

**Claim.** Internal rows never acquire a column outside C.

Maintain this assertion together with the following statement.
For every external row y adjacent to x in C, there is a word W
so far such that

    x ∈ W(C)    and    W(P) ⊆ neighbourhood(y).

Initially use the identity. An external row reaching into C in the
original tree contains the entire parent.

At the start of a round, every active external row adjacent to an
active column in C has f strictly cheaper than **all** of C. Indeed
the statement gives a yes at C, hence a yes at the left sibling.
The resulting active left column belongs to W(P).

A walk from an internal f stays in C and each visited column has
an active internal neighbour. A first move can only use an internal
row, since no external f lies in C. For a second move the internal
neighbour supplies a candidate in C, beating every external one.
This proves confinement for this round.

Now take a new edge from an external row into C. Its walk starts
outside. The last entrance must be a first move via an external
row z to some column v in C. Indeed q(x) in C must be attained
by an internal row, forcing x in C too. Use the old word W for
the edge z to v. The new endpoint lies in D(W(C)). And the walk
reaches f(z), from which it can take **any** active column of
W(P) and continue arbitrarily. Thus the new row contains D(W(P)).
Append this round to W. Old edges keep their old words, completing
the induction.

## How many rows can travel far?

For one test, follow a uniform random root-to-leaf path. The
expected number of right turns where only the right child passes
is at most one. At such forks the expected number of left turns
is the same, and a left turn there loses the test forever.
Thus the expected number of unprotected right turns over a whole
path is at most 2^r−1, even for masks selected in hindsight.
The path is sampled only after the run is fixed.

Put d = ceil(h^(1−δ/2)). Discard the first d levels. At any
remaining depth, a uniform node has fewer than d/4 right turns
in its last d steps with probability at most 4/d by Chebyshev.
The probability of at least d/4 unprotected right turns is at
most 4·2^r/d. Discard both exceptions. Each depth carries the
same winner mass, uniformly distributed over its nodes. So in total
we discard o(N) rows. Every remaining row has a protected ancestor
in its last d steps. All its acquired edges stay below the ancestor
d steps up.

## Counting with a larger displacement

Move the remaining winners up d levels. For a fixed list of length s
respecting this enlarged graph, ignore winners without outgoing
list edges. The moved winners lie on one path since they share the
last loser. Use the independent random choices from the original
example, each winner choosing uniformly among the h times its
**original** subtree leaf count possible labels.

For each loser with preceding winners, let u be the smallest moved
subtree leaf count of such a winner. Split incoming edges according
to the winner's moved leaf count t.

* If t < h·2^d u, there are at most 1+d+log₂ h possible levels.
  At each level only the winners at the loser's **original ancestor**
  can hit it. Their total probability is at most 1/h.
* If t ≥ h·2^d u, charge the winner. All such losers lie in one
  subtree with at most t/(h·2^d) leaves along the common path.
  This gives at most t/2^d possible labels. The winner chooses
  among ht/2^d labels, again contributing at most 1/h.

Thus expected hits are at most s(2+d+log₂ h)/h. Charging the near
edges at original levels removes the exponential loss in d from
the earlier estimate.

For each menu entry try all 2^N discard sets, keeping only those
with o(N) deletions as bounded above and valid moved lists.
For each fixed choice, the number of distinct winners hit is a sum
of independent indicators with mean O(N h^(−δ/2)). Reaching αN/2
hits for fixed α > 0 has probability exp(−Ω(N log h)) by the
exponential moment bound. Union over discard sets and conditioning
on a perfect matching cost only exp(O(N)) as in [the original
count](PRICE_ROUTES.md#a-sharp-obstruction-to-this-description-strategy).
This proves the theorem without a union bound over mask sequences.

[RouteBarrier.lean](../../LinearMatroid/RouteBarrier.lean) proves the walk
equivalence, initial and inductive cut invariant and the single-test
tree count. The asymptotic estimates and menu argument are written
proofs. This analysis uses the same polarity throughout. Reversing
the roles of rows and columns changes the possible entrances.

[Alternating completion](../lower-bounds/DUAL_BARRIER.md) now covers both polarities
by choosing the winner order in preorder and reversing the reachability
test on a dual round.
