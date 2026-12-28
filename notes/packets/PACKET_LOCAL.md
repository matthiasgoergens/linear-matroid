# One true basis and a changing witness for every promotion

The [slice bound](PACKET_SLICES.md) maximised over a different
minor at every cut. We can make all cuts share one basis. We can
also split the targets differently at successive nodes.

Use the same minimum-representative packets. P is the true order,
Q the proxy, G and F their respective greedy bases. A promotion
is a member of F−G. For a node v and a set U of nonbasis labels
inside it, define

    c_v(G,U) = W_{a_v−1}(outside v, inside v) in M restricted to G ∪ U.

Here a_v is the packet cap. Use zero cost at the root and leaves.
All the quantities used below are finite and unweighted.

**Theorem.** Every subset D of the promotions satisfies

    |D| ≤ Σ_v c_v(G, D ∩ v).                                    (1)

In particular D is independent and the same G and D work at all
heights. Replacing D by any larger set of nonbasis labels on the
right is safe by minor monotonicity. Thus we can take a maximum
over two bases G,F **after** summing over the nodes, with U equal
to (F−G) ∩ v. Neither basis needs to be supplied.

For a numerical separation at one height, take k blocks with t
labels each, one copy of each of t parallel classes per block,
and add 2t labels per block of a separate uniform component of
rank kt. At cap two, summing the unrestricted W_1 costs at least
kt since every class crosses every block (k ≥ 2). With common
bases the sum is at most t+k. The uniform component pays at most
one per block. In the other component a crossing parallel class
needs a local target since G has only one member of that class,
and F offers just t targets globally. Taking k=t gives a growing
gap even with rank and corank both linear. This example separates
the estimates on the given layout. The matroid itself is easy.

## Why changing the row is safe

For y in D look up its [canonical dot](../exchanges/INVERSION_MATCH.md)
in the restriction to G ∪ (D ∩ v), separately at every node v on
its path. Keep original positions and ignore absent labels. In
each restriction G is still the P optimum, and deleting other labels
preserves the Q win of y. The row x_v is the first label in P
that kills the marginal of y when starting with its Q predecessors
in the restriction. It belongs to G, with

    P(x_v) < P(y),       Q(y) < Q(x_v).

As v grows the retained sets grow. At any fixed P threshold the
union of the two retained prefixes can only grow. By diminishing
returns the row position can therefore only **decrease**.

Start at the top grouping step. Its output key for y is at most
P(x_v), by the final ordering of packets. At a step v whose output
key is at most P(x_v), charge y here if

    new(y) ≤ P(x_v) < old(y).

Otherwise descend. The next output key equals this old key and the
next row position can only increase. This must stop since the first
input key was P(y). A row can change, so we make no uniqueness
claim about all possible levels of a hit.

At the chosen step the row lies outside v by the usual packet order
argument. For every charge at v we used the **same restriction**
there. Apply the [prefix slice proof](PACKET_SLICES.md#a-pointwise-prediction-bound)
inside it, intersecting each prefix with the retained set. Keep the
original packet boundaries even when their representatives disappear.
The inequalities use the original positions, and a charged packet
still has at most a_v−1 targets. This proves (1).

## Split again after seeing the residual set

There is a stronger recursive test. Start at the root with D.
At each node take the arriving targets U and allow an adversary
to partition U arbitrarily into groups J. For each group one may
remove up to c_v(G,J) targets of one's choice. Pass the rest to the
children containing them. At leaves the arriving set must be empty.

**Every real promotion set can be cleared against every adaptive
partition strategy.** At a node recompute each group's dots on
G ∪ J. The invariant is that every target's row position is at least
the output key at this node. At the root use the final packet key
(the root only concatenates). Grouping or discarding targets shrinks
the restriction, so row positions can only increase. Remove all
targets satisfying the crossing test, paid for separately by the
slice proof in each group. Each survivor has row position at least
its input key, establishing the child invariant. A leaf arrival would
require a row at or after the target in P.

This is a finite test on the unweighted matroid. Work upwards,
recording which sets can be cleared for a given G. Require for
every partition some permitted removals leaving clearable child sets.
At the root maximise the size of a clearable independent set disjoint
from G, then maximise over G. This bounds prediction error. The
algorithm never computes the witnesses. Omitting splits and retaining
all previously charged targets in the restrictions gives (1) directly.

## Exact comparisons and limits

In the [regular hierarchy theorem](PACKET_SLICES.md#a-sufficient-condition-for-exact-linear-comparisons)
it suffices that at each height the sum of local costs for every
single pair G,F is at most C n 2^(−γh). To lift a minor pair, adjoin
the same basis of the contractions and complete both by the same
extension outside the restriction. This is possible because both
partial bases span the same flat. Each local minor restriction is
then a minor of its lifted local restriction, by contracting the
adjoined basis and deleting the extension. Thus the same sparse
level skipping and repair proof gives exact expected O(n) comparisons.

The recursive test can also be used directly on each sparse minor
after skipping levels. If the maximum clearable size is at most m/96
there, that is sufficient. A general proof of such a bound is missing.
In particular local rows need only be distinct **within** their
restriction. Charging them as globally distinct would need a new
argument.

[PacketLocal.lean](../../LinearMatroid/PacketLocal.lean) proves the
restriction rank axioms, marginal monotonicity under nested masks,
row monotonicity and the existence of an exterior crossing with
changing rank oracles. The slice count uses the earlier
[rank budget](../../LinearMatroid/PacketSlices.lean). The full
combinatorial assembly and recursive test are written proofs.
[Finite checks](../../scripts/check_packet_slices.py) recompute
the rows and check the slice bounds locally, including proper
subsets of the promotions.
