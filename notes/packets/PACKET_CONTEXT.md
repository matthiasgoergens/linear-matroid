# A random prefix reveals little about the minor on a packet

[Adaptive requests](../batches/ADAPTIVE_SHUFFLE.md) reuse the same
permutation across many nodes, even at different depths.

Split a matroid into packets of sizes bᵢ. Put the packets in uniform
random order. Inside each packet use a uniform permutation too.
**All these permutations may be arbitrarily dependent.** For instance
the internal permutations can all be deterministic functions of the
packet order. Exact minimum basis optimisation takes expected O(n)
comparisons, even with a hidden partition of entropy O(n).

The key is to count the bits in the **entire minor** on each packet
after contracting the earlier packets. The order of those packets
could predict the internal order perfectly. The minor alone cannot
leak that many bits on average.

There is also a version for a public partition with arbitrary
independent packet priorities and much more general internal orders.
All bounds count comparisons with free structural work. Trees may
depend on the distribution and are correct on every strict order.

## How many minors can one insertion change?

Write Cᵢ for a packet, Aᵢ for the union of earlier packets, and Nᵢ
for the labelled matroid on Cᵢ with rank table

    g(Aᵢ,X) = r(Aᵢ ∪ X) − r(Aᵢ),     X ⊆ Cᵢ.

Set λᵢ = r(Cᵢ) + r(E − Cᵢ) − r(E). For A ⊆ B and X ⊆ C,

    0 ≤ g(A,X) − g(B,X) ≤ g(A,C) − g(B,C).                    (1)

The first inequality is diminishing returns. For the second compare
the gains of adding C to A ∪ X and B ∪ X. Hence if the full rank
stays fixed, **every entry** stays fixed.

Fix the order of all packets except J and try all insertion slots.

* The minor on J takes at most λⱼ+1 values. Its rank drops by λⱼ
  from first to last, and (1) pays for every change.
* At most λⱼ other packets see any variation in their minors.
  Each such packet C sees just two possibilities, according as J
  precedes it or follows it. With A its predecessors excluding J,
  a change costs at least one unit of

      g(A,C) − g(A ∪ J,C) = g(A,J) − g(A ∪ C,J).

  The right sides telescope to λⱼ along the fixed order.

Here J denotes both the distinguished packet and its label set.
The bounds count changes even to ranks of subsets never examined
by the algorithm. Both counts are sharp. Pair each of d labels in J
with a separate outside singleton in a direct sum of parallel pairs.
There are d+1 successive restrictions on J and all d singletons
switch between a loop and a coloop.

## An entropy inequality for random contractions

Let the order come from independent real priorities Uⱼ, with any
laws and public tie breaking. Entropies of the finite tables are in
bits. Then

    Σᵢ H(Nᵢ) ≤ Σⱼ [λⱼ + log₂(1+λⱼ)] ≤ 2n.                     (2)

For a finite output Y determined by independent coordinates, the
chain rule gives

    H(Y) = Σⱼ I(Y ; Uⱼ | U_{<j}) ≤ Σⱼ H(Y | U_{−j}).

Indeed adding later coordinates to Y can only increase each term,
and those coordinates alone convey no information about Uⱼ given
the earlier ones. Apply this separately to every Nᵢ. Fixing all
priorities but Uⱼ leaves only the insertion slot variable. The two
counts above bound the sum of conditional entropies in column j
by log₂(1+λⱼ) plus at most λⱼ binary entropies. This proves (2).
Independence is only a representation of the packet order law.
The internal orders play no role.

For a uniform packet order one also has the **individual** bound
H(Nᵢ) ≤ λᵢ + log₂(1+λᵢ). Use independent uniform priorities.
The diagonal term is as above. For j ≠ i, the conditional entropy
is at most the probability that toggling j before i changes Nᵢ.
Now fix the relative order of all packets other than i and j.
The set preceding i in the experiment omitting j has the same
law as the set preceding j in the experiment omitting i, by symmetry.
Thus the change probability equals the probability of a strict rank
drop on i at the step j in a uniform ordering of all packets except i.
Summing costs at most λᵢ by telescoping. In particular this bounds
the entropy of the minor induced by a uniform random length prefix
of a uniform shuffle of arbitrary outside groups.

## Public packets with independent priorities

Let Πᵢ be the internal order of Cᵢ. For each packet split its labels
independently and fairly into two parts, independently of the input.
Write Jᵢ for the mean mutual information between the two induced
suborders for a given split. Use the **marginal** law of Πᵢ. Then
the expected comparison cost is

    O(n + Σᵢ Jᵢ).                                               (3)

1. Use a virtual order with each packet in public ID order and the
   actual order between packets. Compare representatives for the
   latter. Apply [pairwise separation](../entropy/ARROW_CUT.md)
   with the ID chains as supplied comparisons. Colour entire packets
   independently and fairly. Each unforced pair separates with
   probability 1/2 and the two suborders are independent given
   the colouring. Thus O(n) expected comparisons give an optimum
   in the virtual order.
2. Its counts by packet are the successive rank gains. Recover each
   Nᵢ without learning the packet order. Enumerate all bases with
   these counts and project onto Cᵢ. These projections are precisely
   its bases, since the counts saturate every prefix and arbitrary
   interval bases concatenate. See [packet greedy](PACKET_GREEDY.md#3-recover-a-child-minor-from-counts-alone).
3. Forget the transcript except for Nᵢ when solving packet i.
   Apply [random suborder cuts](../entropy/SUBORDER_CUT.md) to the
   conditional internal law for this minor. For each fixed split
   with suborders X,Y,

       I(X ; Y | Nᵢ) ≤ I(X ; Y,Nᵢ) ≤ I(X ; Y) + H(Nᵢ).

   Thus the expected bill is O(bᵢ + Jᵢ + H(Nᵢ)). Sum using (2).
   The union of local optima is the real optimum.

For correctness off support verify the result in expected linear
comparisons and sort on failure. Impossible transcripts can go
straight to sorting. Fix the coins by averaging. In particular (3)
is linear when each internal order separately comes from independent
nonidentical keys. There need be no joint independence across packets
or between internal and external orders.

## Hidden packets

In [hidden packets](HIDDEN_PACKETS.md) retain the same hidden Z and
contiguity assumptions. Given Z take a uniform packet order σ.
For random packets replace the conditional internal deficit by

    D_marg = E_z Σᵢ [log₂(bᵢ!) − H(Πᵢ | Z=z)].

Then the cost is O(n + I(Π ; Z) + D_marg). Fixed packets remain free
inside this sum. In fact one can retain an arbitrary packet order at
the old outer deficit D by adding Σᵢ H(Nᵢ | Z) to this new bill.

The only use of conditioning on σ in the internal distance estimate
[there](HIDDEN_PACKETS.md#2-two-distance-bills) is to fix the
interval minor. Condition on Z,Nᵢ instead, separately for each i.
The internal exchange graph is precisely the graph at the optimum
of that minor. Its distance code therefore works unchanged and
the extra deficit is I(Πᵢ ; Nᵢ | Z) ≤ H(Nᵢ | Z). All later charges
use the resulting expected distance sum. Apply (2) given Z in the
uniform case. Neither Z nor any minor is supplied to that algorithm.

For example let k = 2^t packets each have t labels. Use the relative
order of the first t packet IDs in σ as the internal permutation of
**every** packet. The former conditional deficit is k log₂(t!),
superlinear in n = kt. The marginal deficit is zero.

## Scope

[PacketContext.lean](../../LinearMatroid/PacketContext.lean) checks
(1), equality of the full tables, and both telescoping bounds for
arbitrary finite packet lists. Entropy and algorithm composition are
written proofs. The general comparison question remains open. In
particular the insertion count alone does not justify tensorisation
for dependent packet priorities.
