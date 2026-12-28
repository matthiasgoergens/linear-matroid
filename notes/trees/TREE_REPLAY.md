# Choose the competing pairs after seeing the sample

[Counting output laws](TREE_CHANNEL.md) gives a different sufficient
condition without a common tree for hybrid tapes.

[A random level](../lower-bounds/LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](../packets/SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

[Random pairing versus fixed batches](../rivals/CLONE_BATCH.md) gives sharp
one-round prediction bounds for p groups of interchangeable labels.
Random comparisons cost Θ(n + p²) in the worst case and a fixed
comparison graph costs Θ(np).

Consider a procedure that spends comparisons to suggest where to look
for competition. It returns a binary tree on some of the labels. We'd
like to sample it a constant number of times, use [simultaneous
packs](SIMULTANEOUS_PACKS.md) on each tree, and take **any** order Q
consistent with what we learned.

The difficulty is that Q can depend on the samples. And for one fixed
Q the most useful competing pairs may change completely from run to
run. Here is a sufficient condition to handle both effects. It concerns
the distribution of the output tree for each fixed input. The tester
can make arbitrarily adaptive comparisons, with no assumption about
batches or savings on repeated priorities.

## What counts as competition?

Use a strict order P with earlier elements preferred and ties broken
publicly. Write G(P) for the greedy basis. Fix k ≥ 1. On a tree T
use the [directed cut width](SIMULTANEOUS_PACKS.md#a-simultaneous-guarantee)
of a request graph. A rectangle of requests across a cut costs one
unit of width, even if it contains a large matching.

Define d(T,P,Q) by this game.

1. Draw any graph of P-true inequalities on the leaves with width ≤ k.
2. Delete as few vertices as possible to leave only Q-true inequalities.
3. Score the number deleted, maximised over the first step.

A matching of m reversed pairs inside one permitted graph scores at
least m. Conversely the endpoints of a maximal matching cover all
reversals, so a score m gives a matching of size at least m/2.
**The matching may depend on the tree.** The graph can contain other
inequalities that make the reversed pairs easier to route.

For example, in a uniform matroid take the rectangle from the true
top r to everyone else. On any full tree it has width one. Its
reversals include a matching of size |G(P) − G(Q)|. This captures
competition even when every pair is independent. For private pairs
on the staircase, put each pair on sibling leaves. A union of the
within-pair requests then has width one. Large numbers of reversals
can thus be detected by quite different graphs.

## A sufficient condition for linear comparisons

Assume the following on the required minors and their duals, with
uniform constants. For every fixed P a tester costs expected O(n)
comparisons and returns a tree T satisfying

    for every Q with |G(P) − G(Q)| > n/192,
        E d(T,P,Q) ≥ βn

for fixed β > 0. The tester sees only P through comparisons. It never
sees Q. Assume also that for fixed P its **output law** admits the
following representation by finitely many independent random choices.

* Changing choice i changes the tree on at most cᵢ labels. That is,
  after removing those labels from both trees and suppressing unary
  nodes the trees agree. Require Σ cᵢ² ≤ Cn.
* Given any two tapes of choices, form hybrids by independently taking
  either version of each coordinate. All hybrid outputs are restrictions
  of **one** binary tree on at most Cn tagged occurrences. A label can
  have many copies there. Each output uses at most one copy per label.

Take C ≥ 1. The representation need never be computed. For example
let each label independently choose a path in a fixed binary trie,
breaking collisions by public label bits. The distribution of its path
may depend on P. One choice moves one label and the trie of both sets
of paths suffices, with separate tags even for identical paths.
Another example fills O(n) slots on a fixed tree by independent blocks
of at most b slots, discarding blanks and keeping only the first copy
of each name. Changing a block affects at most 2b names. Replace each
slot by two sibling alternatives to obtain the common tree.

**Conclusion.** Exact optimisation takes expected O(n) comparisons on
each input. This leaves open how to construct an effective tester for
all matroids. Compared with [recursive discovery](../rivals/RIVAL_RECURSION.md)
the trade is an assumption on the randomness in exchange for freedom
in the comparisons and in the choice of witnesses.

## Two deterministic facts

First,

    d(T,P,R) ≤ d(T,P,Q) + d(T,Q,R).

Take any permitted graph for P. Delete a first cover to leave a Q-true
graph, then a second to make it R-true. Inducing on vertices preserves
width since the cross arc required for a list of surviving requests
has surviving endpoints. Arbitrary edge deletion would be unsafe.

Second, restricting a tree by removing h leaves can only decrease the
score and decreases it by at most h. Extend a graph by isolates in one
direction and delete the missing vertices first in the other. Every
nontrivial directed cut on the survivors comes from the original tree
and vice versa. Thus changing coordinate i changes the score by at
most cᵢ. [Lean](../../LinearMatroid/TreeReplay.lean) proves the triangle
and change bounds in upper-bound form, taking cut agreement as input.

## An order code shared by all hybrids

Take t pairs of tapes. Join their t common trees by a binary tree,
giving V ≤ Ctn occurrences. Lift each order Q of the n names to
occurrences, breaking ties by fixed tags. For 0 < δ < 1 there is a
code of length O_{k,C}(n log(2+t/δ)) bits such that orders Q and R
with the same code satisfy

    Σⱼ d(Hⱼ,Q,R) ≤ δtn

for **every** choice of one hybrid Hⱼ per pair, and also in reverse.

Indeed run simultaneous packs on the joined tree at accuracy δ/C.
For a given hybrid list, lift maximising graphs to their selected
occurrences, adding isolates. Their union still has width ≤ k. Each
cut either separates whole trees or sees requests from just one tree.
Equal transcripts imply that deleting at most δV/C occurrences leaves
only R-true requests. The deletions add over trees. The exceptional
occurrences can depend on the hybrid list.

Here is why we can encode that transcript so cheaply. This is a
counting argument only. In the [pack schedule](SIMULTANEOUS_PACKS.md#choosing-the-scales)
use scales sⱼ = ⌈32(k+1)C/δ⌉ 8ʲ. Let h be ⌈log₂(2+t)⌉ capped at
the global sort stage. For V ≤ 1 use no bits.

* Through stage h encode the full orders within the stage-h blocks.
  They determine all earlier sorts by nesting. On the n underlying
  names this asks for the orientation of a fixed graph with at most
  V sₕ edges, joining distinct names that occur together in a block.
  Tags settle ties. An acyclic orientation is determined by its
  indegrees, since a nonempty balanced graph of disagreements would
  contain a directed cycle. By AM–GM there are at most
  (1+2V sₕ/n)ⁿ possible vectors. This fits the claimed bit bound.
* If stages remain, encode ordinary merge-sort comparison outcomes.
  The two families together have O(V/2ʲ⁻¹) representatives entering
  stage j. Summing O((V/2ʲ⁻¹) log(2sⱼ)) for j > h costs
  O((V/2ʰ)(h+1+log((k+1)C/δ))) bits, also within budget.

The code depends on both tapes in every pair but is fixed before we
choose which coordinates to swap. This order of quantifiers is essential.

## Why constantly many runs suffice

Write μ(Q) = E d(T,P,Q). For t independent training trees we claim

    E max_Q | (Σⱼ d(Tⱼ,P,Q))/t − μ(Q) |
       ≤ n (2δ + O_{k,C}(√(log(2+t/δ)/t))).

Replace the mean by an independent sample average inside the absolute
value and maximum. Jensen bounds the original expectation by this one.
For each paired run and each coordinate independently flip a fair coin
to swap the two values. This preserves the joint law by independence.

Condition on the original tapes. For fixed Q let S(Q) be the sum of
training scores minus the sum of paired scores after swapping. Its
conditional mean is zero by symmetry. One swap bit changes it by at
most 2cᵢ, with sum of squared bounds at most 4Ctn. Exposing the bits
one by one, each conditional expectation increment has mean zero and
range length ≤ 2cᵢ. Hoeffding's lemma gives

    E exp(λ S(Q)) ≤ exp(Ctn λ²/2).

Choose one order per occupied code, say M orders. Summing over both
signs and optimising λ bounds the expected maximum absolute value on
these orders by √(2Ctn ln(2M)). For any other order use the triangle
inequality summed over each half, then the code guarantee in each
direction. Replacing it by its representative costs at most δtn per
half. Divide by t and remove the conditioning to prove the claim.

Take δ = ε/4 and t sufficiently large of order
O_{k,C}(ε⁻² log(2/ε)). The expected uniform error is at most εn.
On each actual training tree run simultaneous packs at accuracy ε
using O(n log(2+k/ε)) comparisons. Every extension Q of those
comparisons has empirical average at most εn, even if chosen
adversarially afterwards. Hence the expected largest μ among extensions
is at most 2εn. At ε = β/384 the probability of **any** far extension
is at most 1/192. Greedy on any extension therefore misses at most
n/96 winners in expectation. Apply [prediction and repair](../repair/PREDICT.md)
with fresh randomness to get the exact result.

## A uniform shuffle also works

Suppose the output is a uniform shuffle of n labels into the leaves of
an arbitrary fixed tree, possibly depending on P through the tree
shape. Approximate its law as follows. Divide the slots into groups
of size B and possibly a smaller last group. Each label independently
chooses a group with probability proportional to its size and draws
an independent continuous priority. In each group fill slots in order
of priority, dropping overflow and leaving unused slots empty.

A single label's draw affects at most 2B+1 labels. For any two tapes
place a copy of each label at every slot in either of its two groups,
using a binary refinement at each slot. This needs at most 2Bn copies.
Completing the empty slots uniformly with the dropped labels gives an
exact uniform shuffle by label symmetry. For a group of size b its
occupancy has mean b and variance ≤ b. Hence the expected number
dropped, half the expected sum of absolute deviations, is at most
n/√B for n ≥ B. For n < B there is no loss.

The actual algorithm still uses exact shuffles. Couple the samples
to the approximate ones in the proof. The expected supremum error
increases by at most 2n/√B, once for the empirical average and once
for the mean, since the score changes by at most the number dropped
simultaneously for all orders. Choose B at fixed target accuracy and
then t. This gives the same constant-run conclusion, with different
constants. More generally the proof tolerates any such coupling with
small expected deletion distance.
