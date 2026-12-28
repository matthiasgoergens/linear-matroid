# Learning a random level can cost the whole tower

[Optimising across shuffles](../packets/SHUFFLE_COUNTS.md) solves **every**
matroid on this very hierarchy in expected linear comparisons, even
with adversarial sibling orders. This note proves a contrasting lower
bound for an intermediate learning objective.

Can we drop the randomness hypothesis from [tree replay](../trees/TREE_REPLAY.md)?
The following example rules this out for learning an order. Choose
any t ≥ 1. Our tester draws one of t equally likely seeds. For each
seed it spends at most n comparisons to place all n labels on the
**same perfect binary tree shape**. Use the deletion score d at width
one. There is a distribution of strict orders P on which every learner
producing a proposed order Q satisfies

    E comparisons + t E d(T,P,Q) ≥ nt − O(n).

The test tree T uses a fresh seed independent of the learner. Q can
be inconsistent with the learnt comparisons. It must be computed
from those comparisons and independent randomness. The result applies
also to an independent posterior draw. Each comparison the learner
uses to run the tester is charged as usual.

Here t = Θ(log* n). Thus the worst-case O(nt) cost of running all t
seeds and using simultaneous packs at fixed accuracy is sharp for
this objective. The same obstruction applies to maximising a
matching of reversals separately on each tree at small fixed error,
since the endpoints of a maximal matching cover all reversals.

## One level per test

Start with unit packets. At a level where the child size is s, put
b = 2^s children into each parent, giving next size sb. Use t levels
ending at one root of size n. The hierarchy is public. Independently
permute the children uniformly at every node. Concatenate recursively.
This is a variant of the [matching advice](MATCHING_ADVICE.md)
construction that permits an actual adaptive tester.

For the chosen level, in every parent sort one representative per
child by balanced mergesort. There are n/(sb) parents so even b s
comparisons per parent fit. Use the resulting child order to fill
successive aligned s-leaf subtrees of the parent's perfect binary
tree, with arbitrary public order inside each child. Join the parent
trees in public order. This tester runs within budget on every input,
even off the support.

Within every such parent request all inequalities from earlier to
later children. They are true on the support. Their union has width
one. A cut inside one child sees identical outside neighbours in a
given direction. A cut above children separates an interval of whole
children from its complement, so in each direction the requests are
a rectangle. Cuts between parents see no requests.

## Encoding the permutations

For each level take a smallest deletion set that makes these requests
Q-true. Its size D is at most that level's d. In each parent number
labels in each child from 1 to s in public order. Choose one coordinate
with the fewest deletions across children. If a parent pays a deletions,
at most a/s of the chosen representatives are deleted. Send

* the coordinate in ⌈log₂ s⌉ bits,
* one bit per child indicating a deleted representative,
* the true rank of every such child in s bits each.

Q orders the surviving representatives correctly. Fill the unoccupied
ranks in that order. Thus the cost per parent is at most
a + b + ⌈log₂ s⌉. These codes are self-delimiting given the hierarchy.
The extra terms sum to O(n) since s at least doubles between levels.
Conditional on Q this encodes P with mean length at most
t E d(T,P,Q) + O(n). Independence and log₂(b!) ≥ b(s−log₂ e)
give H(P) ≥ nt−O(n). A comparison transcript with independent
coins conveys at most its expected length in bits, giving the result.
The same calculation lower bounds the required mutual information
I(P;Q) without reference to any comparison algorithm.

## What survives

* The tester uses a single global seed. A change can rearrange
  essentially all leaves. Low seed entropy alone cannot substitute
  for local randomness in tree replay.
* The [common matching guarantee](../trees/ADAPTIVE_TREES.md) fixes one
  matching before the seed. Here different levels read different
  reversals. Also a merely latent Q realising a predicted basis
  need not be communicated by a learner.
* Even if P is fixed, the price of guessing a **basis** is different.
  For any given matroid, putting the true basis first in public order
  preserves every true feasible exchange in just n bits. Our graphs
  contain entire orders of children, including comparisons between
  winners. Applying the lower bound to actual exchanges would be
  unjustified.

[Lean](../../LinearMatroid/LevelReplay.lean) checks width given the
rectangle property, the interval inequality, survival from a score
bound and uniqueness of a permutation reconstructed from deleted
ranks and surviving order. The tree construction and information
bound are written proofs.

[Finite checks](../../scripts/check_shuffle_counts.py) exercise count projections,
deletion decoding, and dyadic summaries on shuffled trees with and
without misplaced labels.
