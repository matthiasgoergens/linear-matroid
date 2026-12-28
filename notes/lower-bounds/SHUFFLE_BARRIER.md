# A sorting bill for the hidden-interval bound

The **whole-block** score in the [hidden-interval theorem](../pivots/PURE_VOLUME.md)
cannot by itself
prove the general conjecture, even if given **any fixed proper
minor-closed class** of cheap leaves. This persists on two bases
with arbitrarily small relative prefix excess and linear connectivity.

Fix such a class F and ε > 0. Let K count the local witness scores,
zeroed out on blocks whose interval minors belong to F. There are
matroids on n labels and priors for which every random consecutive
partition A, even chosen with full knowledge of the order, satisfies

    H(A) + E K(A) ≥ log₂(t!) = Ω(n log n),       t = Θ(n).

The same holds with expected surprise under any fixed code in place
of H(A). Constants may depend on F and ε. The inputs admit an easy
linear-comparison preparation. This is a lower bound on the proposed
**bill**, with no implication of a comparison lower bound.

## Shuffled packets

Choose a finite H outside F. Make a fixed matroid packet containing
H as a minor and consisting of two disjoint bases (construction
below). Include a separate parallel pair as a direct summand of
the packet. Take N to be the direct sum of t labelled copies of
this packet of size g. Uniformly shuffle the packet order. Keep the
labels of each packet consecutive and its private pair adjacent.
The two members of each pair can also be independently flipped.

We will pad N by k cheap and k expensive labels, keeping the
packets between them, so that the interval minor on the middle
is precisely N. Consider any block B of A of length m containing
s whole packets. If s > 0, its interval minor contains the packet
as a minor by taking that packet's subinterval. Hence B is not
exempt. Each whole private pair contributes two scores ceil(log₂ m).
Indeed in N either member causes the other's spanning transition.
For the larger interval B that transition is unchanged. In the scan
without one member, the rank increments before and after its mate
are precisely those in the pair minor, since the same earlier
prefix has been contracted. Monotonicity leaves no other transition.

Given A, packet positions in the order are known as slots of width g
starting after the k cheap labels. For each block one can identify
the set of whole packets by label counts. For each crossed boundary the unique packet with labels on
both sides is identifiable from the sets preceding and following
that boundary. Thus all split slots are identified exactly, even
for several boundaries in one packet. Only the assignment of whole
packets to slots within B remains. The number of possible shuffles
given A is at most the product of s! over its blocks. Consequently

    H(shuffle | A) ≤ E ∑ log₂(s!) ≤ E ∑ s ceil(log₂ m) ≤ E K(A)/2.

The chain rule proves the claim. The private flips do not have to
be decoded.

## Hiding the direct sum in a highly connected matroid

For any matroid N on E of rank r, freely coextend by a set C of k
elements and then freely extend by a set D of k elements. In other
words take the dual, add k free extensions one at a time, dualise
back, then add k free extensions. For T = X ∩ E the resulting rank is

    R(X) = min(r+k, |X|, r_N(T)+k+|X ∩ D|).

Indeed free extension adds one to rank on sets containing the new
element up to the full rank. Applying the dual rank identity to the
first stage gives min(|X|, r_N(T)+k) on E ∪ C. The formula follows.
Contract C and delete D to recover N. Put C first and D last.

For complementary X,Y the connectivity satisfies

    R(X)+R(Y)−(r+k) ≥ min(k, |X|, |Y|).

If one term takes the full rank cap, the other has at least the
claimed minimum. If both take cardinalities use |E| ≥ r. If both
take the third terms use subadditivity. For the mixed case use

    |X| + r_N(Y ∩ E) + |Y ∩ D| ≥ r+k,

since the old labels of X suffice to complete Y's old rank and
all k labels of D are counted. The reverse case is identical.

For the inner packet apply this padding to H ⊕ H* of rank h = |H|
with k = 2h. Split the old labels and each padding set equally.
Each side has size 3h and rank 3h by the formula. Add the separate
parallel pair, one label on each side.

For the outer padding choose even k proportional to gt, small
enough that k+g ≤ εn for large t, where n = gt+2k. The two bases
of N remain bases after adding half of each padding set to each.
Every prefix P satisfies

    0 ≤ 2R(P) − |P| ≤ k+g.

The lower bound follows from the two bases. Inside C the excess is
at most k. In the middle it is k plus the old excess, contributed
only by the last partial packet and at most g. Inside D it falls
from k to zero. Thus even the [flat-prefix reduction](../pivots/FLAT_PREFIX.md)
and excluding all small separations do not by themselves make
this particular description bound linear.

## What a preparation buys

Select the cheapest and dearest k labels. Contract the former and
delete the latter on this support. The middle now splits into
bounded components. More generally, solve each of the three interval
minors, using a fallback off support. Here C is independent and D
is all loops after the earlier contractions. No packet order needs
to be learned. This suggests alternating cuts with **unordered**
component decompositions before paying for an interval forecast.

[Lean](../../LinearMatroid/ShuffleBarrier.lean) checks the rank arithmetic
for connectivity, recovery, both basis splits, the middle prefix
bound and the elementary power bound for whole-packet assignments.
The construction and entropy argument are written proofs.

[Weighted checkpoints](../pivots/CHECKPOINT.md) implement this improvement
inside the recursion without needing to identify the hidden cuts.
