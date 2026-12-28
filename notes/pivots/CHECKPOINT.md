# Split unordered components for free, even inside hidden intervals

**Update.** [Hidden hierarchies](../structure/HIDDEN_HIERARCHY.md) let the
components have their own hidden partitions, with a separation
from the single-partition score below.

The [shuffled packets](../lower-bounds/SHUFFLE_BARRIER.md) force a sorting bill
on the original [hidden interval score](PURE_VOLUME.md). Here is a
stronger bound that gives linear cost on that example. It also
allows different measures of distance for different components.
The measures can depend on the unknown order at no description cost.

Use any consecutive partition A. Form the minor of each block by
contracting earlier blocks and deleting later ones. **Inside each
such minor separately**, take its direct sum components C. For each
nontrivial C choose any probability measure on the gaps between
successive labels in its actual order. For x in C let p(x) be the
mass between x and its first spanning witness in C, including every
gap separating the two endpoints. Set

    J(A) = ∑ ceil(log₂(1/p(x))).

Ignore loops and coloops. Infinite terms give a vacuous bound. For
any fixed minor-closed class with a linear comparison solver we may
also omit all components belonging to that class.

**Theorem.** On an arbitrary matroid the expected comparison bound
for every A and every choice of measures is

    O(n + log₂(1/w(A)) + J(A))

for one always correct randomised algorithm given only the matroid
and the subprobability code w on partitions. The prior version is
O(n + H(A) + E J(A)). The pointwise guarantee follows by the same
finite minimax argument as before, optimising the scores separately
on each order. In fact the prior algorithm uses only the joint law
of the order and A.

* Uniform mass within each component pays local rank distances.
  For the shuffled packets use three blocks, padding, middle and
  padding. The middle components have bounded size. A fixed proposal
  identifying these three sets suffices on the support.
* To recover the whole-block distance bound, start with uniform mass
  on the block gaps. Map every gap inside a component's span to the
  corresponding component gap and distribute any unused mass there
  arbitrarily. This preserves at least the original separating mass.
* Assign each active label any gap separating it from its witness.
  Give each gap mass proportional to the number assigned. Then a
  component of size m pays at most m times one plus the entropy of
  the assigned gap of a uniform label. This refines the
  [interval hitting bound](../structure/RECIPROCAL_WIDTH.md) when only a few
  labels need the less popular checkpoints. The assignments need
  never be computed.

## Algorithm and projection

Run the [one-step bracket algorithm](PURE_VOLUME.md). In each open
piece, split into direct sum components **before** the median step.
Solve trivial or recognised cheap components immediately. In every
other component take one median and recurse on each side as before.
Interleaving across direct summands has no effect on greedy decisions.

Here is why this works even when earlier calls already took components.
For the proof only, project every current minor onto a fixed hidden
block B by contracting all remaining labels before B and deleting
all remaining ones after B. This projection is always a minor of the
original block minor. An interval cut meeting B commutes with the
projection, adding just the corresponding prefix contractions and
suffix deletions inside B. When following a direct summand, discard
the other summands by contracting their labels before B and deleting
the rest. This gives the same chosen summand, and in the projection
just deletes some labels of B. Loop and coloop pruning permits either
operation. Hence every pure component used for a median lies in a
single original component C of B, and cheap components remain cheap.

The witness of any active x survives as well. Outside summands do
not affect its span predicate, and interval cuts can only truncate
the prefix sequence. Thus if x is still active, its witness is
exactly the one used to define p(x). Witness endpoints can disappear
only when x ceases to be active or is itself removed.

## One gap at a time

Count median buffers in C by their number t of earlier pure median
ancestors. At depth zero these buffers have disjoint label sets of
total size at most m = |C|. Their spans need **not** be disjoint.

Fix any original gap g in C. Say a buffer straddles g when it has
labels on both sides. The total size of depth-t buffers straddling
g is at most m/2^t. Indeed a buffer that misses the gap can never
regain it. Of the two sides of a median, at most one straddles g,
and that side has at most half the parent's labels. Further bracket
cuts and unordered component splits divide those labels disjointly.
They cannot increase the total even when all their spans overlap.

Average over g using the chosen measure. A buffer containing active
x straddles every gap separating x and its witness. Consequently

    ∑_{x active at pure depth t in C} p(x) ≤ m/2^t.

At depths 2j and 2j+1 together, at most 2m/2^j visits have
p(x) ≥ 2^(−j). These sum to at most 4m. Every other visit has
j < ceil(log₂(1/p(x))), allowing at most twice that score in
visits per label. The pure active bill is at most 4n + 2J(A).

The insertion and mixed-piece estimates are unchanged. A mixed
piece pays for all its component children by its size. A pure piece
has only pure descendants. This gives the same volume inequality
as before and proves the theorem.

[Lean](../../LinearMatroid/Checkpoint.lean) proves the one-gap halving
and aggregation, weighted inequality in integer mass units and
the large-mass count. Projection, witness survival and the full
probabilistic argument are written proofs.
