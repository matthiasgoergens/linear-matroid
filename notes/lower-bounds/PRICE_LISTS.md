# How many separate price lists does a reduction need?

A global price can say too much about one exchange. If two labels
are consecutive, **any** gap separating them gives their position.
A list can forget absolute positions, yet the same problem survives
even if we ask only for a useful reduction to small local solves.

## Model and tradeoff

A [truthful list](../prices/SIBLING_ORDER.md) has source and target
labels. Every source before a target asserts a true comparison.
Lists may overlap, use different roles, and be arbitrarily long.
A price vector for a group of labels gives one list by sorting the
prices, sources before targets on ties. Keep only endpoints on the
proper sides of their prices. This includes [relay prices](../prices/RELAY_PRICES.md).
In a menu we may guess such an endpoint mask in one bit per occurrence.

Fix 0 < δ < 1/4. Take m a large multiple of eight and packet rank
b sufficiently large depending on δ, with b ≤ log₂ m. There are
binary matroids of size n = Θ(mb), supplied as two bases, with
linear girth and cogirth and connectivity at least 1/64 of the
smaller side on **every** cut. For the orders constructed below,
a menu of at most 2^D records, each containing at most q truthful
lists on its intended inputs, needs

    D ≥ Ω_δ(m log₂(m/q)) − O(m)                       (1)

to attain a [row reduction](../certificates/ROW_BLOCKS.md) of
score s−h ≥ δn with block size a ≤ δb/8 on every order.
Here 1 ≤ q ≤ m. We grant the following freedoms.

* Choose the record with full knowledge of the order. After that
  choice give away all comparisons across packets and all internal
  comparisons in every packet touched by an asserted internal pair.
* Choose **any** basis, either polarity, any s retained rows and
  any h suspended columns. Every exchange from a retained row to
  an unsuspended column must be certified forward or stay in a
  common block. Take transitive closure freely.
* More generally, instead of the row test, choose any partition
  into blocks of size ≤ a and get every internal order. Seek a set
  U guaranteed to contain w true winners on every completion, with
  2w−|U| ≥ δn. This includes the [auxiliary matroid](../pivots/IDEAL_CORE.md)
  test. The partition itself can be chosen in hindsight.

The guarantee must follow from the asserted comparisons and
giveaways. There is no inference from the encoder's choice as a
side channel. Allowing an arbitrary comparison transcript to choose
the lists costs its description length in D. If those comparisons
are themselves used as certificates they must also be accounted
for as lists or within the giveaways.

With b fixed this rules out q = o(n) for D = O(n) even with any
prescribed fixed local cap, by choosing b large enough. With
b growing but o(log m) it rules out any q ≤ m^(1−ε) at linear
description length. This is a restriction on **certificates**.
It is not a comparison lower bound on finding an optimum or on
other uses of the transcript of price search.

## Two orders after local solves

Consider consecutive packets. The slice of a packet contracts all
earlier packets and restricts to the packet. Suppose an untouched
packet has 2b labels, slice rank b and every subset X has slice rank

    r(X) ≥ min(b, |X|) − e,        e = ceil(3√b).             (2)

Within it group the intersections with the proposed blocks into
two halves, adding whole intersections until the first side has at
least b labels. Its size is at most b+a. The sum of side ranks
is at least 2b−a−2e. Preserve the internal order of each half.
In one completion put the first half first, in the other the second.
Do this independently in all untouched packets. Comparisons inside
blocks stay true, including in blocks spanning several packets.
Nothing else can force a comparison inside an untouched packet
by transitivity since a path leaving a packet cannot return.

A label winning when its side is second also wins when it goes
first, by diminishing returns. The number of common winners here
is exactly twice the packet rank minus the two side ranks, at most
a+2e. With k padding winners and u touched packets the total
common winner count is therefore at most

    k + ub + (m−u)(a+2e).                                    (3)

The reversed dual has the same bound by the dual rank formula.
Every set U as above forces at least 2w−|U| common winners.
Equivalently use [reversible windows](../cuts/LOCAL_CUT.md#after-adaptive-comparisons).

For the row claim, contract all basis members except the s rows,
then delete the h suspended columns. By the
[row reduction](../certificates/ROW_BLOCKS.md) its optimum W is the
union of local answers using the fixed orders inside the blocks.
Thus W is the same on both completions. Restoring suspended columns
can only cost old winners, so the rank-s answer after contraction
lies in W together with the h columns. Each of these s winners
wins in the original as well. This gives the second test with
w=s and |U|=s+h. The row condition itself needs no local orders
before the partition is chosen.

## Counting the lists

Use eight consecutive groups of m/8 packets. Shuffle inside each
group independently and uniformly, keeping packets contiguous.
Take k = ceil(δmb/16). Since n = 2(mb+k), for large b a score
of δn in (3) requires u ≥ δm.

For a fixed record assign each touched packet to its first list
asserting an internal pair. Choose a fixed such pair in that list.
In any one list their **source positions force the order of the
assigned packets**. An earlier source precedes the later pair's
target, so the earlier packet must come first. The assignment and
relative orders are determined by the record alone.

If u_i touched packets lie in group i, their relative order is
uniform on u_i! choices. At most q^u_i choices respect the lists,
since a word of list names determines a merge of fixed sequences.
For u ≥ δm the probability of a valid record is at most

    q^u / ∏ u_i! ≤ (8eq/u)^u.

Here e in the factorial estimate is Euler's number. Union bound
over the menu gives (1), with exponentially small success probability
below the bound when m/q grows. Independent random menus obey the
same probability bound. No volume restriction entered the count.

## Binary realisation

Use [I | A] with mb+k rows. In the core of A use eight diagonal
blocks. Each is the direct sum of m/8 copies of one invertible binary
b-square D₀ satisfying (2) in [I | D₀]. Use independent uniform
bits strictly above the eight-block diagonal, zeroes below, and
independent uniform bits wherever a padding row or column occurs.
Put padding identity labels first, then the eight groups, then
padding columns last. Within each packet allow **any order**.
Contracting earlier groups removes exactly their coordinates after
contracting padding. Thus the packet slices are the specified
matroids. The dual reverses the groups and uses the transpose.

For (2) take a random b-square. Eliminating selected identity
columns reduces the rank deficit to that of a rectangular submatrix.
For fixed dimensions u ≤ v, rank loss at least e requires an
e-dimensional left kernel. There are at most 4·2^(e(u−e)) choices
of subspace by counting ordered independent generators and dividing
by the number of ordered bases. Each is killed with probability
2^(−ev). Transpose if needed. Union over ≤ 4^b submatrices gives
o(1) failure, while invertibility has probability at least 1/4.

Here are details for the absolute expansion constant. The
[padding proof](../structure/BINARY_PADDING.md#why-all-cuts-expand)
gives simultaneous full connectivity on cuts of smaller size
l ≤ c_δ n and invertibility of A with probability bounded away
from zero. For larger cuts, the sum of ranks of the two crossing
rectangles is the connectivity. If ≥ l/8 padding labels of either
type lie inside, use their random rectangle against ≥ l/8 opposite
labels outside. Otherwise write r_i,c_i for counts of core rows
and columns inside group i. Connectivity is at least Σ |r_i−c_i|
by invertibility of each diagonal block and block triangularity
of both crossing rectangles. If this is below l/8, the sum of
min(r_i,c_i) is ≥ l/4. Outside, the sum of the analogous minima
is ≥ mb/2 − k/2 − l/16, since l ≤ mb+k.

Choose a median group by these outside minima. Each group contributes
at most mb/8, so strictly before and strictly after it there are
at least l/8 outside units on each side for large m. At least l/8
inside units are on or before the median or on or after it.
Use earlier rows against strictly later columns across the cut.
In either case this gives a random square of side ceil(l/8).
The same rank tail as in BINARY_PADDING and a union bound give
connectivity ≥ l/64 simultaneously. This uses only a constant
number of independent shuffles, regardless of b.

## What local prices recover

For 1 ≤ q ≤ m partition the packets publicly into q batches of
size at most ceil(m/q). Send each batch's induced packet order
and, in each packet, the mask of the cheapest b labels. One list
per batch concatenates these packets, with the cheap half as
sources before the expensive targets, using ID order within halves.
These lists are truthful on every supported order. Their bill is

    O(n + m log₂(m/q))

bits, matching (1) when the second term dominates. In every packet
at most e winners are in the expensive half and at most e losers
in the cheap half. After the cross-packet giveaway take the true
basis, drop those expensive rows and suspend the cheap columns
that lost. All other internal edges are certified. All blocks may
be singletons. Equivalently the first halves provide a prediction
missing at most me winners. Thus **independent local orders remove
the sorting bill**, at q=m, even under arbitrary internal orders.

[PacketHalves.lean](../../LinearMatroid/PacketHalves.lean) proves
the margin bound from the rank windows, side deficit arithmetic,
list chronology and uniqueness of a merge from list names.
The [checker](../../scripts/check_packet_halves.py) evaluates the
stronger s−h inequality for arbitrary row choices directly.
The random representation, probability count and structural
reductions are written arguments.
