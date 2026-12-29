# A soft reporting problem equivalent to matroid optimisation

A [refinement history](REFINEMENT_HISTORY.md) can change Θ(n log n)
membership bits. What if **each label changes exactly once**? There
is still a sorting cost hidden in the change times. But a version of
the [first-report idea](../heaps/DRAIN_GREEDY.md) with arbitrary
constant excess is exactly as hard, up to constants, as one basis.

## Model

Partition the N labels into ordered packets. The unknown strict
order visits whole packets in reverse packet order. Inside each
packet it is unrestricted. A public sequence of frontiers starts
with one interval of packets and ends at the individual packets.
Each step splits some intervals into consecutive pieces. For each
frontier, run greedy left to right through its intervals, using the
unknown order inside each. Equivalently take the optimum of the
direct sum of the corresponding slices with the original keys.

Assume the initial basis takes each packet entirely or leaves it
entirely, the final basis is complementary, and every membership bit
changes just once. This can be a promise on inputs. Let S_j be the
set of labels that have changed by frontier j. Both endpoints and
**every size** s_j = |S_j| are public. Indeed the number taken in each
packet is its rank increment in the packet scan, and the direction
of every change in it is known.

For fixed 0 < ε ≤ 1/192 ask for increasing reports T_j satisfying

    S_j ⊆ T_j,              |T_j − S_j| ≤ εN,               (1)

simultaneously. Report each label only on first inclusion. A step
can be empty. The schedule is offline. In particular one may consult
the keys of a later packet while constructing an early report.

**Theorem.** Expected linear comparisons on every promised input
for (1) are equivalent to Las Vegas expected linear comparisons for
arbitrary matroid basis optimisation. Only two splits are needed for
the hard direction. In contrast, [exact reporting](SWITCH_BARRIER.md)
can take Ω(N log log N) comparisons on a fixed balanced tree of
connected binary examples, even with public endpoints.

### Bisection costs one input volume per level

Group the snapshots by floor(s_j / (εN)). Keep only the last
snapshot of each nonempty group, and both endpoints. For every
snapshot use the exact switched set at the end of its group. This
satisfies (1) by monotonicity, even across a large single jump.
The known empty answer can be used at the initial snapshot.

Solve the retained sequence by bisecting its indices. With both
endpoints of an interval known, all bits that agree there are known
at the midpoint. Contract known winners and delete known losers in
the midpoint matroid. The exact greedy answer of that minor gives
all remaining bits, by [residual correctness](../../LinearMatroid/LocalOrder.lean).
Each unresolved label goes to exactly one of the two children.
Consequently the total size of exact calls is

    ≤ N ceil(log₂(1 + floor(1/ε)))

since the initial snapshot may contribute one extra index. With a
general comparison rate R(N) up to size N, the cost is thus
O(N R(N) log₂(2/ε)). No confidence amplification is required.
This also handles any prescribed list of q intermediate snapshots
exactly with at most ceil(log₂(q+1)) levels.

### Hide an arbitrary basis in the middle

Given M on n labels choose any basis B, with complement X. Use the
[paired extension](PAIR_ENVELOPE.md#expansion-attaining-the-bound)
with all singleton blocks. Add a parallel mate for each member of
B, forming packet P, and a series mate for each member of X, forming
packet S. Let U be all original labels. For a set Z the expanded rank
counts one per series pair met, plus the M-rank of the original
labels represented by OR on parallel pairs and AND on series pairs.
Both U and P ∪ S are bases of size n. This construction preserves
binary representability when present.

Put the packets in public order U,S,P. The hidden input order is
P,S,U with public orders on the mates and the original order on U.
Only comparisons inside U can cost anything. Let G be the true answer
of M. The scans are

| Frontier | Actual scan | Winners |
| --- | --- | --- |
| one interval | P,S,U | P ∪ S |
| U,S together, P separate | S,U,P | S ∪ G |
| all separate | U,S,P | U |

Indeed after S the rank on adding any original subset A is
|S| + r_M(A). The middle greedy increments on U therefore reproduce
the original problem exactly. Ranks zero and full need no comparisons
and can be treated separately.

Every label switches once. In the middle S₁ = P ∪ G. Intersect
the middle report with U and trim to rank arbitrarily. This misses
at most 2εn ≤ n/96 winners. Apply [fresh prediction and repair](../repair/PREDICT.md)
to get the exact solver. At this accuracy even an arbitrary erroneous
mask with expected Hamming error ≤ N/192 at the middle would suffice
by padding or trimming to rank.

## Where a new algorithm could help

The bisection proof currently calls the full optimiser. The open
direction is to produce the reports directly. For example, in the
three-packet case we know exactly which old winners leave at the
first split and how many labels join them. The only hidden information
is *which* new winners join. A procedure that insists on exact
change times throughout a long schedule can spend superlinear cost
even though every individual label has only one event.

[Lean](../../LinearMatroid/SwitchTimes.lean) proves the rank identity
and the middle greedy test for the displayed rank formula, the
one-branch rule, and correctness of the midpoint solve under its
endpoint invariant. The extension construction, comparison accounting
and composition with repair are written proofs.
