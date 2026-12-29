# Exact selection with dense eligibility and sparse exceptions

[Many dense regions](ASSIGNMENT_REGIONS.md) allow an unbounded tree of
interacting staircases and improve the dependence on induced matching
number for a single dense region.

There are n slots with costs and a bipartite graph of jobs eligible
for slots. Among maximum matchings, find one minimising the sum of
the occupied slot costs. This is minimum basis in a transversal
matroid. Break cost ties by slot ID.

Split the public eligibility graph into H and F. Put t equal to the
**induced matching number of H alone**. This is the largest number of
disjoint H edges with no other H edge between their endpoints.
No restrictions link F to H.

**Theorem.** For bounded t and O(n) edges in F, exact optimisation
takes expected O(n) comparisons on each input. The result includes
all minors and duals at the original size scale. More generally put

    B = n + Σ_v ⌈log₂(1 + deg_F(v))⌉.

For n positive the expected comparison cost is

    O(n [log₂(2+t) + log₂³(2+B/n)]).                           (1)

Structural work is free and may be exponential. The proof combines
[hidden cuts](../general/HIDDEN_CUTS.md) with the
[adaptive balls algorithm](ADAPTIVE_BALLS.md). It does not require
a conjecture about general matroids.

For example let each job accept any initial segment of one common
slot list and also any private list of exceptions, with linear
total exception length. The initial segments are nested, so t ≤ 1.
The same applies to a bounded number of different lists, even
allowing a job to use several prefixes. Colour each edge by a list
that supplies it. An induced matching contains at most one edge
of each colour. Arbitrary sparse links between these systems are
allowed. Both the dense part and the exceptions can touch every
vertex. Even a matching of exceptions can make the induced matching
number of the full graph unbounded, for example by giving all jobs
the first half of the slots and each job its own distinct extra slot.

## Why density can help

Fix a maximum matchable set of jobs once. Every slot basis can be
matched to exactly those jobs by the alternating component argument
in [the sparse theorem](ADAPTIVE_BALLS.md#applications). Drop other
jobs, which cannot increase either parameter. For each basis G
choose such an assignment f canonically, without using any weights.
Write f(j) for the slot occupied by job j.

Starting with a free slot x, we may move any job j eligible at x
to x and free the slot f(j). Draw an arc x → f(j) for each such
possibility, including loops. Write R for reflexive reachability.
If x is outside G, y belongs to G and x R y, then G−y+x is a basis.
Take a simple path and move its jobs in order. Simplicity ensures
these are different jobs still at their original slots.

We want to mark exchanges admitting a walk through the dense
part. Define a relation on outsiders x and winners y by

    T(x,y) iff some slot a and job j satisfy
                 x R a,   H(a,j),   f(j) R y.                  (2)

Every pair is a feasible exchange. In (2) we allow **walks**.
A simple path extracted afterwards may lose the marked step, which
is harmless for feasibility.

**The induced matching number of T is at most t.** For each pair
(xᵢ,yᵢ) in an induced matching choose witnesses aᵢ,jᵢ. If H(aᵢ,jₖ)
then T(xᵢ,yₖ), so i = k. Consequently the witnesses themselves
form an induced matching, including distinctness on both shores.
This proof works for any relational product L H R with arbitrary
relations on either side.

Now superpose the canonical assignments of two bases G and G'.
The alternating paths pair G'−G with G−G', and toggling one gives
a feasible exchange at both bases. Orient a path from x outside G
to y in G. Each step through a job j has the form

    a — j — f(j).

If its new edge a — j is in H then (2) holds. If its **old**
edge j — f(j) is in H, insert the loop f(j) → f(j) just after the
step. This too proves (2). Thus every path whose pair is absent
from T uses only F, in both assignments. Counting only new edges
would leave the walk length uncontrolled on the way back through
matched jobs.

[Lean](../../LinearMatroid/DenseAssignment.lean) proves the product
bound, reachability of marked pairs and this split for all walks,
including the old-edge loop. The matching, price and probabilistic
reductions below are written proofs.

## A prediction on m surviving slots

Lift every basis of the current minor to the original problem using
the same exterior choices. Adjoin a fixed basis of the contraction
set and a fixed completion outside the restriction. This works
because all intermediate bases span the same set. Exchanges on
live labels in a lifted basis descend to feasible exchanges.
For a dual minor lift the complementary basis and transpose the
exchange relation. Induced matching size is unchanged.

For each candidate basis form (2) at its canonical lift and keep
the live pairs, oriented from winning to losing slot in the current
problem. There are at most 2^m candidates. Apply the
[price menu argument](../general/HIDDEN_CUTS.md#one-pass-simultaneous-over-cuts)
to these graphs, with δ = 1/100000. In O(m log₂(2+t)) deterministic
comparisons we certify every edge for the true basis except those
touching at most δm labels. Indeed the graph is known from the
candidate mask. For a correct mask all directions are true by
optimality, and the induced matching bound gives the required
O(m log₂(2+t)) bits of prices. The argument applies to a subgraph
of exchanges and does not require it to be an induced subgraph.

Fix a transcript of this preparation. Take any two orders P,Q
consistent with it. Pair their differences by the alternating paths
above. All pairs reverse, so none has its direction certified.
At most δm pairs can lie in the marked relation for P. All remaining
paths use F exclusively. Importantly the assignment for P is the
one used in the price menu, independently of Q.

Charge every vertex of an F path its term in B, including endpoints.
Paths are vertex disjoint. At most δm have toll above

    b = ⌈B/(δm)⌉.

Join live slots in a public comparison graph if they are connected
by an F walk of toll at most b, allowing inactive interior vertices.
Its maximum degree is at most 2^b by coding a neighbour or stop
at each vertex and padding the code. Thus in this transcript we
have the [prediction interface](ADAPTIVE_BALLS.md#the-interface)
with at most 2δm missed pairs. The two bases use the **same**
symmetric exchanges on all other pairs.

For precision about conditioning, the partition and posterior
argument there can start on the restricted set of orders at this
leaf. Every later posterior stays there. Only the matching loss
in [step 3](ADAPTIVE_BALLS.md#3-prediction-and-exact-repair)
changes, from δm to 2δm. The prior error bound is now at most

    (2 + 10 + 1/2 + 1) δm < 14δm.

The same minimax argument with comparison penalty δ gives error
at most 15δm < m/96 on each order. The total comparison budget
per prediction is O(m [log₂(2+t) + log₂³(2+B/m)]).

Finally [fresh prediction repair](../repair/PREDICT.md) works on
all subsequent dual minors. The linear term sums geometrically.
For the other term use the same exponent 1/100 and concavity bound
as in the sparse theorem, with the original B throughout. This
proves (1).

## Directed paths

The same bound applies to choosing minimum-cost starts of a
maximum collection of vertex-disjoint directed paths to prescribed
exits. Take n to be the network vertex count. In the bipartite
tail-to-head incidence graph of the arcs, permit a bounded induced
matching part plus O(n) other arcs. For example each vertex may
reach an initial segment of one destination order in one step,
as well as having arbitrary sparse links.

Use the [resident construction](ADAPTIVE_BALLS.md#applications).
Give each vertex a resource. Each nonexit has a compulsory resident
eligible for its own resource or an out-neighbour's. Each possible
start gets a separate selectable item eligible only at its own
vertex. This is the transposed assignment convention, with residents
and selectable items on the priced shore. Contract the residents.
Following their displacements from occupied starts gives the paths,
and a linkage gives an assignment by shifting the residents along
it. Home and start edges contribute only O(n) sparse incidences.
The dense part is a restriction of the tail-to-head graph.
The minor guarantee applies to this contraction.

## An application to comparison covers

The [ordered block theorem](../certificates/ORDERED_BLOCKS.md)
can still pay for many buckets on a staircase. Here is a different
route when the public proposal graph has induced matching number t.
For each fixed ε > 0, O_ε(n log₂(2+t)) expected comparisons suffice
to extend **every actual cover D** to a cover of all possible active
edges by adding at most ε|D| vertices, on every run. Extra O(n)
public proposals can be compared directly.

First we can find a maximal active matching in this time. Use the
[private fallback construction](../certificates/STABLE_MATCHING.md#what-a-leaf-must-do).
Each row is a job, its neighbours are real slots at their column
costs, and it has a private slot at the row cost. Put the real
eligibility graph in H and the private edges in F. The optimum
assignment uses only active real edges, since otherwise the row's
unused private item improves the answer. No unmatched row and
unused real slot can form an active edge either.

Take the endpoints S of this matching. They cover all possible
active edges by replay and |S| ≤ 2|D| for every actual cover D.
Defer edges within S to the price procedure below. For each
shore of S separately, consider its proposals to vertices outside
S. Make q = ⌈4/ε⌉ copies of each S vertex and find a maximal
active matching to the outside, reversing order and roles when
needed. Cloning preserves induced matching size. Ties between
copies are harmless, since copies compete only with distinct
opposite labels.

Call an S vertex full if all its copies are matched. Add all full
vertices to D. Each newly added vertex has q distinct matched
partners in D, disjoint across both runs. This costs at most
|D|/q. All remaining possible edges lie inside S together with
the matched outside labels. Indeed if a copy and an outsider are
both unmatched their edge is impossible by replay. This leaves
at most (q+1)|S| labels.

On this small set run the hidden-cut price procedure once on the
original proposals for **all pairs of shore masks**, taking tolerance
ε/(4(q+1)). For the rectangle remaining outside the enlarged D all
proposals are true in the intended direction. Except for at most
ε|D|/2 more endpoints, all are now certified. Adding those endpoints
proves the claim. The masks are selected in hindsight. No assumption
is made that all covers of the individually forced edges can be
realised in a single completion.

This last argument works even for arbitrary proposal graphs as
a reduction to two tasks, maximal matching with copies and additive
simultaneous certification on a set of size O_ε(|D|) when S is
chosen from a maximal matching. The bounded induced matching
assumption pays for both tasks here.
