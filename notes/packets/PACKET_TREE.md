# A limit of arbitrary hidden hierarchies

**Update.** [Multiscale repair](../repair/SCALE_REPAIR.md) solves the recursive
packet construction in linear expected comparisons on every order,
without a padding-order promise.

The [hierarchy theorem](../structure/HIDDEN_HIERARCHY.md) can handle any fixed
number of nested shuffles with a linear bill. Can the same bill
suffice on all matroids if the tree, description and gap measures
are chosen optimally? **No.** This obstruction is for a sufficient
bound. The examples themselves take linear comparisons on the stated
support, even with a check giving correctness off support.

Fix any proper minor-closed class F exempt from the gap score.
For each height h there is a matroid with n labels and a distribution
on orders such that every valid hidden tree T satisfies

    H(T) + E[V(T) + J(T)] = Ω(hn)       as h grows.

T may depend on the realised input and private coins. Constants can
depend on F. The same bound holds with expected surprise under any
fixed code. The sizes grow very fast, so this is an unbounded factor,
not a logarithmic lower bound in n.

## Packets within packets

Use the [padding operation](../lower-bounds/SHUFFLE_BARRIER.md) with two free
coextensions and two free extensions. Put the coextensions first
and the extensions last. The result is connected, and its core is
recovered as an interval minor. The two-basis property is preserved.

Start with one fixed connected bottom packet of size g. Its core
is a fixed two-basis matroid outside F plus a private parallel pair
as a separate summand. Such a core exists by the inner construction
in the padding proof. Keep the pair adjacent. Fix the internal order
apart from an optional independent flip of this pair.

A higher packet has as core the direct sum of t labelled copies of
the preceding packet of size m, where

    t = 2^(4m).

Randomly permute the t children, keeping each contiguous, then put
the padding around them. All shuffles are uniform and independent.
Use h such levels. If L is the number of bottom packets, there are
at most L−1 internal packets, and gL ≤ n ≤ (g+4)L.

## The first split of an intact packet

Every packet P is a consecutive interval giving a connected minor.
It stays together down any path of T until an **ordered** node
splits its labels between children. Indeed its canonical projection
is connected, so a direct sum split cannot divide it. Call this
first node f(P), or leave f(P) absent if the packet stays together
to a terminal. It is determined by T and the fixed label sets.

Follow one representative of each bottom packet. On its path from
the outer packet down to the bottom, record f(P). Number ordered
nodes along the representative's T path from the leaf towards the
root, starting at one, and use zero for absence. The numbers weakly
decrease. Every path position is paid for by one of three accounts.

1. A distinct positive number costs a visit of the representative
   to an ordered node, at most V(T) over the representatives.
2. An adjacent repetition of a positive number means a parent and
   child were both split for the first time at the same node.
3. Zeros count packets left intact at a terminal.

We bound the last two accounts even when T is chosen adversarially
after seeing all shuffles.

## Repetitions reveal a shuffle

At an internal P let s be the number of children Q with
f(P) = f(Q) present. The cuts at f(P), restricted to P, give a
consecutive partition. Each child divided by these cuts is identified
at its slot in the shuffle. Indeed its boundaries are at known offsets
since the children have equal sizes, and at an interior cut exactly
one child has labels on both sides. That child's identity is known
from the sets in T. If f(P) is absent use s = 0.

Conditional on a realised T there are at most (t−s)! possible
shuffles at P. Write Z_P for its actual shuffle. In bits,

    I(Z_P ; T) ≥ E[s] log₂ t − 2t,

using log₂(t!) ≥ t log₂ t − 2t. A repeated child contributes at
most m representative visits. Since log₂ t = 4m, the expected
number R of repetitions over all paths satisfies

    4R ≤ ∑_P I(Z_P ; T) + 2∑_P t ≤ H(T) + 4L.

The first sum is bounded by joint information because the shuffles
are independent before conditioning. The second sum counts packet
tree edges. This avoids charging the same bit on multiple levels.

## Zeros cost local gap mass

Let a count the bottom descendants of a maximal intact packet.
All of it lies in one component of one terminal, by connectedness.
That component contains a minor outside F. The a private pairs
retain their mutual witnesses since each is a two-label interval
minor. Their gaps in the component are distinct. Their contribution
to J is therefore at least 2a log₂ a by convexity of minus log.
For a = 1 this lower bound is zero.

Every representative in this packet has at most 1 + log₂ a zeros
because each level at least doubles the bottom count. Maximal intact
packets are disjoint. Thus the number of zeros is at most L + J(T)/2.
Together the three accounts give

    (h+1)L ≤ E V(T) + H(T)/4 + 2L + E J(T)/2.

This proves the claim. The same proof survives adding a final layer
of linear-size padding for high connectivity, by counting just the
original packet paths.

## A way around this example

The order of siblings is irrelevant to the answer. Predict the
coextensions in, the extensions out, and solve the bounded bottom
cores. Indeed each padding prefix is independent, the core splits
after contracting it, and the suffix adds no rank. Induction gives
the exact answer on the support. Verify the proposed basis once
using the [set-extrema verifier](../../THEORY.md), falling back to sorting
on failure. The support cost is expected linear. The algorithm can
use the fixed construction or find one by uncharged search with the
prior. It works even when the shuffle itself has huge entropy.

The lesson is specific. We repeatedly pay for **every** label
between the few padding labels. With trusted unweighted structure,
one can instead prescribe contractions and deletions at every
level and check their joint effect once. A general replacement
would need to find enough such prescriptions when there is no
single reliable one.

[Lean](../../LinearMatroid/PacketTree.lean) checks the path charge for
weakly descending codes, the size estimate and a relaxed accounting
inequality. The conditional counting and graph arguments are written
proofs.
