# One tree can test many hidden spanning sets

[Shared representatives](SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

[Simultaneous packs](SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

A tree on m labels can earn information about a matroid on a million
other labels. Its price depends only on m. Moreover, the labels doing
the spanning can themselves be losers in the global greedy scan.

Here are three consequences of [tree comparisons](TREE_PRICES.md).

* An arbitrary matroid admits a local comparison test. Under a
  hypothetical hard prior, **every** tree on **every** subset must
  fail a quantitative density test, even allowing hidden choices of
  witnesses after the order is seen.
* Several trees can cooperate on one loser, each contributing just
  part of its circuit. One rank charge pays for the errors.
* A bounded **fractional load per element** of local laminar circuit
  covers suffices for exact Las Vegas expected linear comparisons.
  The number of trees can be unbounded.

Use the minimum convention and break ties publicly. Only comparisons
are charged. The unweighted computations can be exponential.

## Full nodes in a completely arbitrary matroid

Fix a public tree on a subset U and a hidden order P. A node S is
full at a cut if the labels of S before the cut have rank r(S).
Call y **covered** if some node containing y was full strictly before
y arrived. These labels lose by closure. We do not ask that any
quota system describe independence.

**Transfer.** For any fixed δ > 0 use the deterministic Oδ(|U|)
comparison procedure of the tree lemma. There exists Z ⊆ U of size
at most δ|U| such that in **every** order Q extending the transcript,

    |G(Q) ∩ covered(P)| ≤ r(Z).

This is simultaneous over matroids, with Z allowed to change. Neither
the covered set nor Z is an output. G denotes the global greedy basis.

**One common mask.** Let W be all uncovered labels in U. Mark S if
W ∩ S spans S. For a covered y choose a node V containing y with
earliest full time k, measured by the number of labels processed,
with time zero allowed. We claim V is marked.

Process V up to time k. If x among these labels is covered, its
witness T was full strictly before x. Since it meets V and finished
before k, it cannot contain V. Thus T is inside V, and x contributes
no rank in the scan of V. All rank increments through time k come
from W. Hence W ∩ V spans V. Every live label of V arrived by k,
since later labels there are covered by V itself. So y has a first
marked ancestor S inside V and **all** of W ∩ S precede y.

Apply the tree lemma with this W, these marks and every covered y.
Contract Z in Q, retaining its elements as loops. The earlier labels
together with Z contain W ∩ S for each covered y outside Z. Thus
none of the covered labels wins after contraction. The contracted
winners form a subset of G(Q) by diminishing returns, of cardinality
r(E)−r(Z). This proves transfer. It also explains why one missing
witness used by thousands of sets costs only one rank.

For instance let a,b,c be parallel with a < b < c, and take the tree
on just b,c. It covers c using b. The only true winner is a, outside
the tree, so the tree cannot contain c's fundamental circuit at G.

## Cooperative witnesses

After any public preparation take trees on possibly overlapping
subsets, total leaf count m. For each tree privately choose a mask W,
marks and designated outsiders as in the simultaneous tree lemma.
Each designated y receives all labels in W under its first mark,
provided they are all cheaper than y. These choices may depend on
the entire order P. The public trees must be chosen before the
corresponding comparisons.

For each y take the union of its receipts across trees and any
predecessors certified in the preparation. Count y if this union
spans y. For example two different trees may supply the two other
members of a triangle, neither supplying a whole circuit. Taking Z
to be the union of the exceptional sets proves the same transfer
bound, with |Z| ≤ δm, by exactly the contraction argument above.
We can even close the receipts transitively through intermediate
labels outside Z. For paths through Z one must justify that the
needed earlier endpoint is still available.

## A density test for the general conjecture

Fix a prior on P and let p_y be the probability that y wins. For a
fixed tree on m labels let D(P) be the covered set, or **any** set
obtainable by the hidden receipts above using that tree alone. Put

    score = E sum over y in D(P) of p_y.

If score ≥ ηm for a constant η > 0 and m > 0, the tree earns a
constant rate of learning. Indeed run transfer with δ = η/2, write
T for the transcript and q_y for the posterior marginal. Draw Q
independently from the posterior given T. Transfer gives

    E sum over y in D(P) of q_y ≤ δm.

Subtract and apply Cauchy–Schwarz. The expected sum of squared
marginal changes is at least (score − δm)²/m when score ≥ δm,
hence at least η²m/4. This costs Oη(m) comparisons. The same proof
works in the reversed dual, replacing the marginals accordingly.

Thus on [priors with vanishing learning rate](../prediction/POSTERIOR.md) the
supremum of score/m over all nonempty local trees must vanish.
One can use several trees and a preparation costing O(m) comparisons
if the scored labels number at most m in each run. The proof then
conditions on the entire transcript, including the preparation.
A positive density for every prior with variance above n/192
would prove the general conjecture. We do not know this.

**What a counterexample would have to hide.** Choose any one
cheaper circuit witness per loser, including the loser itself,
and weight each circuit by the expected sum of the corresponding
p_y. The weights sum to the variance. On a vanishing-rate sequence,
every subfamily passing the [component test](CIRCUIT_FOREST.md)
must have weight o(size of its union), uniformly. Indeed put its
component tree on that union. For each chosen C its node has rank
|C|−1, hence is full before the last member of C. This conclusion
holds for every choice of witnesses and also on the dual side.
In particular the density condition can be checked by an unweighted
search given a prior. A small local family can suffice even when
every single relaxation loses most of the total witness weight.

## A minor-stable sufficient condition

Give each local tree T a nonnegative fractional weight w(T). Say it
covers circuit C structurally if some node S contains C and has
rank |C|−1. Require

    for each circuit C,  sum of weights covering C ≥ 1,
    for each label x,    sum of weights of trees containing x ≤ K.

For fixed K ≥ 1 this gives expected O_K(n) comparisons for exact
optimisation. One can find the weights by finite linear programming.
The trees and all ranks here are unweighted.

**Minor stability.** Delete labels by intersecting the nodes with
the remainder. For a contraction choose a basis B of the contracted
set. Each residual circuit C lifts to an original circuit D inside
B ∪ C containing C, by minimal dependence. A node S covering D
projects to a set containing C with residual rank at most

    r(S) − |B ∩ S| ≤ |D|−1 − |D outside C| = |C|−1.

The reverse inequality holds since it contains C. Removing duplicate
nodes and empty trees cannot increase load.

**Prediction.** For each tree include it independently with
probability min(1,8w(T)). Expected total volume is at most 8Kn.
For every true loser fix one cheaper circuit witness before sampling.
The chance that no selected tree covers it is at most exp(−8),
using the product bound. Every hit gives a full node. Run transfer
with δ = 1/(2048K) and predict by greedy in any common extension.
The expected number of false positives is at most

    n exp(−8) + 8Kn δ < n/96.

Equal basis sizes give the same number of misses. Predict on a dual
minor by reversing the order on the primal minor and complementing.
[Fresh prediction and repair](../repair/PREDICT.md) finishes the proof.

**Separation from a bounded number of global trees.** On the edges
of the complete graph on t ≥ 5 vertices take rank t−1. Allow all
sets of that size as bases except the t vertex stars. This is a
matroid. For basis exchange, two possible replacements of a removed
element cannot both be forbidden since distinct stars meet in just
one edge. If there is only one replacement it gives the other basis.
Every smaller set extends to a basis by the same intersection bound.
Each star is a circuit and a flat, since adding any outside edge to
all but one of its edges gives a basis. The stars as separate local
trees plus the whole ground set give load three, covering also
every circuit of size t. Yet any laminar relaxation preserving a star
needs that very star as a node, by flatness. All stars intersect
pairwise, so at least t global laminar systems are needed. This
example separates the hypotheses. Sparse paving itself has simpler
algorithms.

## Verification

[TreeSpans.lean](../../LinearMatroid/TreeSpans.lean) proves the earliest
full node lemma, simultaneous nearest-mark witnesses and the rank
bound on promotions for any order respecting the surviving links.
It uses the rank axioms, with no assumption on the global matroid
class. The production of the links uses the partially formalised
tree lemma. The distributional and fractional arguments are written
proofs.
