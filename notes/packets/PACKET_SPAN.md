# Charge each hidden packet for its own span

Use the [interleaved packet model](INTERLEAVED_PACKETS.md), with
**no restriction on interleaving**. In the full order Π let b_i
be packet size and s_i the distance from first to last occurrence
inclusive. Define

    S = Σ_i b_i log₂(s_i/b_i).

**Theorem (written proof).** For every matroid the expected
comparison cost of an exact tree is

    O(n + I(Π ; Z) + D + F + E S).                            (1)

Here Z specifies packet identities and the orders of fixed packets,
D is the mean entropy deficit of the first-appearance order σ given
Z, and F the joint deficit of the random internal orders V given
Z,σ. Priors, rank computations and code design are free.

The sum of spans counts open packets over all positions. Hence
S ≤ n log₂(Σ s_i/n) by Jensen. Bounded **average** overlap suffices
for linear cost when the information charges are linear. A packet
can start first and finish last with arbitrarily many intervening
packets. Even n/log n labels in very sparse packets cost O(n) in
S if the rest have bounded expansion.

For example take one fixed packet of n/2 labels and n/2 singletons,
with the singleton order uniform. Start the long packet first and
alternate with the singletons. The first-appearance deficit is
log₂(n/2+1), S ≤ n/2 and the previous window parameter is n/2.
The same proof permits hidden packet identities and unequal lengths.

## 1. A word code that survives arbitrary restrictions

Let W be the packet word, using indices in σ instead of names.
With n known, mark first occurrences by a bit per position. Send
all multiplicities in unary and the positive gaps between successive
occurrences of each index using O(1+log₂ gap) bits each. The gaps
for i sum to at most s_i, so Jensen (pad by a zero and use log(1+gap))
gives total cost O(n+S). Given W, σ and V with Z one can reconstruct Π.

Now partition the positions arbitrarily into terminal lists, each
in induced order. Suppose for each list we know the labels present,
their packets and the restriction of σ to the packets present.
**All terminal packet words together still cost O(n+S) bits.**
In each list send the first-position mask and the same gap code.
The total restricted spans of all fragments of i are at most s_i,
since each counts only positions belonging to its own list inside
the original span.

We still need the local order of first appearances. For each present
i send the number of names later in σ that first appear locally
before i. Decode by inserting names in reverse σ order at those
zero-based indices. Each inversion charged to i uses a distinct
position in i's original span, namely the local first appearance of
the other name. This remains injective across lists. Thus for i
at most b_i counts sum to at most s_i. The same concavity estimate
applies. No assumption on how the lists were chosen is needed.

## 2. Charge one actual exchange per packet

Here is a bound independent of span that we will also use with
other layout codes. Put

    B = n + D + F + H(W | Z).

For each packet i let g_i be the least **full label rank distance**
across an exchange at the optimum G with exactly one end in i,
using n if absent. Then

    E Σ_i log₂(n/g_i) = O(B).                                 (2)

Encode (σ,V) given Z. Send W by its conditional code, G in n bits,
and V literally by enumerating internal permutations at cost
Σ_random i log₂(b_i!) + O(n). Now choose one nearest external
exchange per nonisolated packet. Colour packets red or blue to
retain at least a quarter of total distance savings on arrows
from red packets to blue ones. Indeed this holds in expectation
for independent fair colours. Send colours and mark the retained
rows. In each retained packet identify the incident label x by
its ID within the packet, at cost O(1+log b_i).

Use L = floor(log₂ n)+1. For every unmarked packet send its index
in σ in L bits. This locates **all blue labels** by W and their
internal orders. For a marked row the nearest exchangeable blue
label to x can now be determined. If x wins use the earliest
exchangeable blue loser, otherwise the latest exchangeable blue
winner. All such neighbours are on the required side, and one
attains g_i. Send g_i with the [offset code](../entropy/ORDER_ENTROPY.md#why-an-expensive-order-can-be-compressed)
of width L. From x's full position read its packet index in W.
This argument allows a single blue label to serve arbitrarily many
red packets.

The savings per offset are at least half log₂(n/g_i) less a constant.
The ranks baseline kL exceeds log₂(k!) by O(n), since k log₂(n/k)
is O(n). Comparing the mean length against H(σ,V | Z) proves (2).
The literal internal orders cancel against their entropy up to F.

Use the [stopped client](HIDDEN_PACKETS.md#1-the-algorithm), with
N = 2^h anchors and h = floor(log₂(n)/2). Write t_i for the number
of levels touching i. As soon as 2^m ≥ b_i a continuing component
touching i contains an external exchange incident to i, by connectivity.
Thus one of b_i labels still shares its cell with a position at
least g_i ranks away. Apply the [collision estimate](HIDDEN_PACKETS.md#3-how-long-can-a-packet-be-queried)
at distance g_i on either side of each label, omitting impossible
directions. The survival probability is at most
min(1,16b_i n/(g_i 2^m)). Summing over levels gives

    E Σ_i t_i = O(B),                                         (3)

since Σ log₂ b_i ≤ n. No independence between survival and the
choice of component was used.

## 3. Path and terminal costs

Apply [the individual path argument](INTERLEAVED_PACKETS.md#2-individual-path-bits)
with two changes.

* Use Section 1 to send W in the internal distance code. This gives
  E Σ_random x log₂(b_i/l_x) = O(B + E S) for the capped nearest
  exchange distances l_x. The individual bit estimate sums to
  O(B + E S) since log(s_i/l_x) = log(s_i/b_i) + log(b_i/l_x).
* For a fixed packet flagged because its span contains an anchor,
  send the initial sample count in O(log n) bits. The flag has
  probability at most min(1,s_i/√n). Its expected initial cost
  is O(log₂(1+s_i)) by concavity between 0 and √n and the trivial
  bound above √n. The increases in sample count along the packet
  sum to at most the number of anchor draws inside its span, with
  expectation ≤ s_i. Send them by the gap code, allowing zeros.
  Jensen again gives O(b_i(1+log₂(s_i/b_i))) expected bits.
  Unflagged packets use the common path bits from (3).

For the terminals, Section 2 pays for the orientation of the
co-occurrence graph as in [hidden packets](HIDDEN_PACKETS.md#5-order-only-packets-that-meet-again).
Now use the restricted word code of Section 1. The [independent
slot reference](INTERLEAVED_PACKETS.md#4-fill-the-slots-with-a-product-reference)
for each random fragment f charges log₂(u_f!) + O(u_f) plus
u_f log₂(v_f/u_f), where u_f is the fragment size and v_f its
span in its terminal. For each i, Σ u_f = b_i and Σ v_f ≤ s_i,
so the extra sum is at most S. All the remaining information and
fragment interleaving inequalities there are unchanged. Since
H(W | Z) = O(n + E S), substitution proves (1).

[Lean](../../LinearMatroid/PacketSpan.lean) checks inversion containment,
the aggregate restricted-span bound and the extremal distance
identity. [Tests](../../scripts/check_packet_span.py) decode fragmented words
and check the two span budgets. The probabilistic argument is written.
