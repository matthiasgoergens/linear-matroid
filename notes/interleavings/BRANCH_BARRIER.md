# A sorting lower bound for nonadaptive laminar projections

A **safe projection** of M is a matroid Q on the same labels whose
greedy winners always win in M, for every strict order. Equivalently
Q is a quotient of M. We allow loops in Q. A safe projection of the
dual is used with the reverse order and certifies losers.

**Theorem.** There are binary matroids on n labels, of rank n/2,
with the following properties.

* Every safe laminar projection on either side has rank O(n^(2/3)).
* Choose **any number** of such projections before seeing the weights.
  Compute their individual optimum bases. If the union of their
  certificates has expected size Ω(n) on a uniformly random order,
  the expected number of comparisons is Ω(n log n). All the solves
  may share comparisons. The comparisons themselves may be adaptive.

The family may be random independently of the input. We require
exact answers. The second statement concerns algorithms that determine
which labels win in each specified projection. Just reporting the
union, selecting projections after comparisons, or certifying other
labels from the transcript could all behave differently.

This rules out a tempting generalisation of the [nested projection
method](../structure/CIRCUIT_QUOTA.md). Even branching and sharing comparisons
do not suffice in this model. It also separates the model from
unrestricted optimisation on random orders, where [median recursion
has a linear expectation](../entropy/ORDER_ENTROPY.md).

[Here is the exact cap optimiser](../heaps/BRANCH_QUOTA.md) for a specified tree.

[The extension to advice and grouped answers](../lower-bounds/MENU_BARRIER.md)
allows the weights to influence the plan and the algorithm to
report only a union for each group.

## A sparse binary presentation

Let d grow through multiples of four and put m = 65536 d³, n = 2m.
Take a bipartite graph on m labels per side, of maximum degree d,
such that on **either** side every set A of a ≤ d² labels has at
least 3da/4 distinct neighbours. At least da/2 of these have exactly
one neighbour in A, since the sum of their degrees into A is at most
da. Call these private neighbours.

For existence, take the union of d independent uniform perfect
matchings, merging repeated edges. For fixed a ≥ 1 let b = 3da/4.
Failure on one side has probability at most

    binom(m,a) binom(m,b) (b/m)^(da)
    ≤ [ (em/a) e^(3d/4) (b/m)^(d/4) ]^a.

Indeed for one matching the probability all a images lie in a fixed
b-set is at most (b/m)^a by sampling without replacement. Since
b/m ≤ 1/65536, the bracket tends to zero uniformly in a (even using
em/a ≤ em). Sum a geometric series and double for the other side.

Let A now denote the zero-one incidence matrix between the two sides.
Represent M over the binary field by [I | A]. The identity labels
are on the left. For each right label y its fundamental circuit Cᵧ
consists of y and its neighbours. All these circuits have size at
most d+1. The dual has exactly the same description with the two
sides exchanged, by [Aᵀ | I] and reordering columns.

## How a small circuit passes through a quota tree

In a safe Q every M-circuit C is cyclic in Q. Indeed, put C first
with any x in C last. M rejects x so Q must too. Conversely every
greedy rejection is witnessed by such a circuit through the rejected
label in the prefix. Diminishing returns then gives rejection in Q.

Drop the loops of Q from the tree. Think of labels as leaves of
capacity one and of internal nodes as capping the sum of child ranks.
One can binarise with redundant large caps. Starting at the root,
split at every visited node of capacity greater than d and stop at
the others. The resulting disjoint blocks B cover the nonloops and
each local matroid Q_B has rank at most d.

**Every Cᵧ restricted to B is cyclic in Q_B.** On at most d+1 labels
all caps above the blocks are redundant, including when one label
is removed. Equality of total ranks upon removal therefore implies
equality in the affected block. The block ranks are computed locally,
without ancestor caps. Also every winner in Q wins in its own block,
since capping sums can suppress a rank jump but cannot create one.

Let H be any flat in Q_B and T = B ∖ H. No Cᵧ meets T exactly once,
since that element would be spanned by H. Consequently

1. every right label in T has a left neighbour in T,
2. every private neighbour of the left labels of T belongs to T.

In particular, a nonempty T contains a left label. These conclusions
apply even if some labels of Cᵧ were dropped as loops or lie in
different blocks.

Take H empty, a flat since we removed loops. Writing a for the number of left labels in B, its rank is at most a since every right label is spanned
by the left ones by local cyclicity. When a ≤ d², private neighbours
give |B| ≥ da/2. Otherwise |B| > d² and rank is at most d. In either
case d rank(Q_B) ≤ 2|B|. Sum over blocks to prove the first bound.

## A common prefix works for all trees

Fix ε > 0. Except with probability o(1), the first ceil(εn) labels
of a uniform order hit the private neighbours of **every** nonempty
left set of size at most d². The failure probability is at most

    Σ_{a=1}^{d²} m^a exp(−εda/2) = o(1).

Call any prefix with this hitting property good. Goodness is
monotone and independent of the choice of trees. In every block
of every safe projection, the complement of a proper flat containing
the block prefix now has more than d² labels. Otherwise its left
labels violate the hitting property by the two observations above.

Fix a good ordered prefix P, a projection Q and an unseen label x.
In a uniform random continuation,

    Pr[x wins in Q | P] ≤ 1/d.

For a nonloop x look in its block. The next rank jump, if any, is
uniform among the labels outside the current closure. These are
all unseen, and scanning spanned labels does not change the closure.
At each jump the conditional chance of seeing x as that jump is at
most 1/d². There are at most d jumps. This argument allows choosing
Q from P and x **before** drawing the continuation.

## Why sharing comparisons still costs sorting

Write π for the order and Y for the complete tuple of answers.
Work first with primal projections. At an ordered prefix P call x
active if some primal projection accepts x when it comes next.
For each active x choose one such witness Qₓ from P and x alone.
Define D(P,Y) to contain the active x reported by their chosen Qₓ.
Write X for the actual next label.

Condition on a good P. Compare two distributions of (X,Y).

* In the true joint distribution, X belongs to D exactly when it
  is active. Write p for this probability. It is the chance this
  position contributes to the union of primal winners.
* In the product of the conditional marginals, draw X independently
  of Y. The probability q that X belongs to D is at most 1/d by the
  preceding bound for each fixed witness.

By data processing for relative entropy applied to this single event,
in bits,

    I(X ; Y | P fixed) ≥ KL(Bern(p) || Bern(q))
                       ≥ p log₂ d − 1.

The last inequality uses binary entropy at most one and drops the
nonnegative term (1−p) log₂(1/(1−q)). Zero probabilities are handled
by continuity. This argument uses a different witness for every
possible next label. It never guesses which projection actually
certified a label from the transcript.

Sum by the chain rule for I(π ; Y), averaging at each prefix length.
Ignore the first ceil(εn) positions and bad prefixes, losing at most
ceil(εn) + o(n) in expected covered positions. For W the union of
primal winners we get

    H(Y) ≥ (E|W| − ceil(εn) − o(n)) log₂ d − n.

The reverse scan gives the same bound for the union of dual winners.
Take the larger bound, or average them. If expected combined coverage
is at least δn, choose ε = δ/4. Since log d = Θ(log n), the tuple
has entropy Ω(n log n). For randomised algorithms condition on all
independent coins and average the inequalities before choosing the
side. A binary comparison transcript is a prefix code for its leaf,
and Y is determined there, proving the claimed comparison bound.

## A counting proof with a tail bound

For every fixed δ > 0, the probability of covering at least δn
labels **and** spending fewer than cδ n log₂ n comparisons tends
to zero, for a sufficiently small positive constant cδ. Thus if
coverage is guaranteed, the lower bound holds with high probability.
Here is a proof without entropy.

Use ε = δ/8 and b = floor(√d). For fixed Y and prefix P with m′
remaining labels, keep D(P,Y) if P is good and b|D| ≤ m′. Otherwise
replace D by the empty list. Call a position a hit when its next
label belongs to this shortened list.

For the **actual** random report, conditional on any good prefix,
E|D(P,Y)| ≤ m′/d by the fixed witness bound. Markov gives probability
at most b/d that the list is too long. Thus the expected number of
positions lost to long lists is at most nb/d, with no independence
assumption. With probability 1−o(1) fewer than δn/8 positions are
lost this way and all prefixes from ceil(εn) onwards are good.
Apply this argument separately in both directions. If total coverage
is at least δn, one side covers at least δn/2 positions and hence
has at least k = floor(δn/5) hits for all sufficiently large n.

Now **freeze** a proposed report Y. Its lists give a test on the
permutation tree with at most m′/b marked children out of m′ at
every node. At most 2ⁿ n! / bᵏ permutations have at least k hits.
Indeed, assign each path weight b raised to its number of hits.
The outgoing multipliers at a node sum to at most 2m′. Induction
bounds total weight by 2ⁿ n!, proving the count. This step does
not assume a frozen report is typical or correct on these paths.

For fixed coins at most 2ᴸ reports can occur within L comparisons.
Union bounding over them and the two directions gives

    Pr[coverage ≥ δn and comparisons ≤ L] ≤ o(1) + 2^(L+n+1) / b^k.

Since log₂ b is asymptotic to (log₂ n)/6, one can take
L = floor((δ/60)n log₂ n). All bounds are uniform in the coins.
This also implies the expectation version since coverage never
exceeds n.

## The output requirement matters

For every cocircuit D take the rank-one projection on D with loops
elsewhere. It is safe because no circuit meets D in exactly one
element. Together these projections certify **exactly the optimum**.
Indeed the fundamental cocircuit of each winner relative to the
optimal basis has that winner as its cheapest label, by the exchange
criterion. Thus the theorem applies to a concrete family that covers
half the labels on every order. Merely computing its union is the
original optimisation problem. On random orders this takes linear
expected comparisons by the unrestricted algorithm above.

There is a second distinction. Even if the algorithm determines all
projected answers internally and throws them away, the proof still
applies whenever the comparison leaf and random coins determine the
tuple. The amount of data physically written is irrelevant.

## Formal scope

[BranchBarrier.lean](../../LinearMatroid/BranchBarrier.lean) works with a
binary quota tree on the nonloops. Given the fundamental supports,
their size bound, the expansion implication and their cyclicity in the
tree, `barrier` proves d times rank is at most twice the leaf count.
It derives the descent through large caps and the local rank and
private-neighbour bounds. The flat lemma also covers nonempty flats
for the random prefix argument. [ThinPaths.lean](../../LinearMatroid/ThinPaths.lean)
checks the permutation count and its sum over at most 2ᴸ reports
using induction on remaining positions. The expander existence proof, binary
representation, reduction to the tree hypotheses, probability and
information bounds are written proofs.
