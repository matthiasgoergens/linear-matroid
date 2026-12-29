# Routing disagreement through promoted pairs

[Crossing rectangles](CROSSING_PAIRS.md) disprove linear robust
matching loss. Removing k labels can destroy Ω(k log k / log log k)
pairs even with two optimal bases and two surviving perfect matchings.

Consider two possible greedy answers after a comparison transcript.
An exchange whose direction changes between the two orders is a
candidate for further comparison. How much freedom is there to
change *which* pairs disagree if we ignore k exceptional labels?

Here is a necessary condition for large loss in the
[robust matching problem](DOT_CELLS.md) when both surviving reversed
graphs are matchings. After dropping O(k) pairs, the disagreements
between those matchings must be coverable by O(k) paths. This
remains true on **every subset** of the disagreements, with routes
restricted to that subset. The paths use off-diagonal exchanges
whose directions agree in both orders. We also give a disjoint
routing condition at every price threshold.

These are structural tests on two orders. They do not require the
comparison algorithm to know them, and do not yet supply a linear
algorithm for finding the optimum.

## Two matchings

Contract common winners and delete common losers of orders P,Q,
leaving complementary bases of size d. Delete k vertices from the
two reversed exchange graphs, assuming each remaining graph has
maximum degree one. Use the [pair reduction](PAIR_BUDGET.md#isolate-the-pairs)
to keep s = d−t pairs of the first matching, with t ≤ k. Call the
endpoints xᵢ and yᵢ, winners under P and Q respectively.

On these endpoints use the two fixings A,B, contracting the discarded
winners of the respective bases and deleting the discarded losers.
Both have rank s. Their greedy answers on **any one order** lie
in the greedy answer of the ordinary restriction R. Put
w = rank(R)−s ≤ t. Either answer misses at most w winners of the other.

In A at X (all x labels), draw j → i for j ≠ i if xⱼ supports yᵢ.
Each yᵢ also has its own diagonal. We have

    P(xᵢ) < P(yᵢ),     Q(yᵢ) < Q(xᵢ),
    j → i implies P(xⱼ) < P(yᵢ) and Q(xⱼ) < Q(yᵢ).

Thus the arrows form a DAG. Choosing one endpoint per pair gives
a basis of A. In topological order each pair becomes parallel
nonloops over all preceding pairs by its fundamental circuit.

In B at Y write σ(l) = j if y_l has a reversed exchange with xⱼ.
This is a partial injection. Under P the B answer switches precisely
these pairs, by [independent components](IMPROVING_CUTS.md). Since A
takes X under P, at most w indices lack an image. Each fixed point
already gives a common inversion. Let m count defined nonfixed indices.

## A path condition on any mask

Choose any S of defined indices with S disjoint from σ(S).
Draw l ⇒ i on S if both conditions hold.

* P(xᵢ) < P(x_{σ(l)}).
* There is a nonempty A path from σ(l) to i, with **every vertex
  after the first in S**.

Such a step satisfies

    Q(y_l) < Q(x_{σ(l)}) < Q(yᵢ) < Q(xᵢ).

**Theorem.** The graph on S can be covered by at most w vertex-disjoint
directed paths, counting isolated vertices. In fact put T equal to
P with the y labels of S promoted to the front, preserving the order
on each side. At most |B(T) − A(T)| paths suffice, where A(T),B(T)
denote greedy answers.

For an arbitrary subset of the m indices, three-colour it so no
index has the colour of its image. This is possible since the
undirected conflict graph has degree at most two. The three path
covers use at most 3w paths, each with its own colour's routes.
Thus if every such path has at most h vertices we lose at most

    t + w + 3hw ≤ (2 + 3h) k

pairs in the original matching problem. One can use a different
colouring on each subset. A simpler upper bound on h ignores the
route and uses just the displayed Q inequalities and the P test.

## Why promotion forces the paths

In B the promoted labels win, and each blocks its paired x.
No new reversed exchange at Y arises, so the other components
retain their P decisions. In A every promoted label wins as well.
Let L be the indices l in S with x_{σ(l)} losing in A on T.
All the remaining |S|−|L| such x labels are A-only winners.
Hence |L| ≥ |S|−|B(T)−A(T)|.

In A contract the promoted labels and restrict to X. A basis
consists of X outside S by the diagonal property. The P optimum
in this minor is precisely the set of x winners on T. Indeed no
unpromoted y can win. Its entire original X support still precedes
it in T. Compare the displayed basis with this optimum by
[feasible inversion matching](EXCHANGE_PACKING.md#a-feasible-inversion-matching),
using an artificial order putting the displayed basis first.
Every l in L gets a distinct i in S with xᵢ winning, cheaper than
x_{σ(l)}, and able to replace it in the displayed basis.

To see the route, in A take the flat spanned by the promoted y
labels and X outside S except x_{σ(l)}. The exchange puts xᵢ
outside this flat. For any such index in S, its y is inside, so
some off-diagonal predecessor's x is outside as well by the
fundamental circuit. Follow these predecessors backwards. The
only possible exit is σ(l), and the Q order rules out cycles.
This gives the required route. The resulting |L| arrows have
distinct heads and distinct tails and increase in Q. They form
a path cover with |S|−|L| paths.

## Simultaneous routes at a threshold

Fix any P cutoff. Keep l in L with x_{σ(l)} up to the cutoff.
There are **vertex-disjoint** A routes from all those σ(l) to
distinct i in S with xᵢ winning up to the cutoff. Each route stays
in S after its start. The pairing may change with the cutoff.
Individual endpoint price inequalities are only claimed for the
preceding path-cover theorem.

Indeed, in the contracted problem remove these starting x labels
from the displayed basis. Every removed label is spanned by the
optimum winners up to the cutoff since it lost in that prefix.
Those winners outside S are still in the displayed basis. Thus we
can complete back to a basis using only winning endpoints in S
up to the cutoff. Let J be their indices and K the start indices.

Undo the contraction. Relative to X this basis adds the y labels
of S and drops the x labels on K and S minus J. Match the dropped
x labels to added y labels by feasible exchanges at X. Such a
bijection follows from Hall by contracting the retained x labels.
Read a matched xⱼ,yᵢ as a step j → i or a diagonal loop. Each
start in K has only an outgoing step, each end in J only an
incoming step, and every other index of S has one of each.
Following the steps proves the claim. In particular, at the last
cutoff at most |S|−|L| routes can need an intermediate vertex.

## Verification

[PromotionPaths.lean](../../LinearMatroid/PromotionPaths.lean)
checks the escape from a spanning set, propagation to the missing
coordinate, strict Q separation and the common restriction budget.
The matching and linkage arguments are written proofs.

[The checker](../../scripts/check_promotion_paths.py) tests 50,976
masks on 12,849 binary presentations with orders, including all
sizes through three up to simultaneous relabelling, seeded larger
inputs and two specific witnesses. It uses the excess rank of
stacking the two representations as w, since the stacked matroid
dominates both. Only 16 masks have |S| > w in this check. The
sharper promotion estimate is positive on 1,855 masks. In 29 cases
direct arcs alone cannot match all required tails to cheaper winners.
