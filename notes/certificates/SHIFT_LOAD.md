# Choosing the groups can take a linear number of comparisons

[A direct prediction](PROXY_LOAD.md#fixed-pairs-on-hidden-shifts)
gets at most tm+2 false positives by comparing fixed pairs.

The [local load test](LOCAL_LOAD.md) can use exponentially many hidden
descriptions of prices, but its groups must be public. Can we choose
them by inspecting the unweighted matroid? **No, even for connected,
simple, cosimple binary matroids supplied as two disjoint bases.**

Fix the constants in that test, including degree d ≥ 1, missed
fraction 0 < δ < 1, load coefficient η > 0 and the bounds on total
group size, menu exponent and Kraft mass. Call a preparation
successful if some entry rules out every selection of at most dn
unverified exchanges with degree ≥ d at (1−δ)n or more vertices and
load < η c_R on each valid offer R.

**Lower bound.** There is a distribution for which success with
probability at least 1/2 takes Ω(n) expected preliminary comparisons.
This holds even allowing arbitrary overlaps of the public groups.
One can first learn arbitrary bits instead if those bits only choose
the groups and menu, with no comparisons credited as certified.
Even that choice takes Ω(n) bits. The implicit constant depends on
the test constants. The menu can include the true optimum as advice.

**Upper bound on the same law.** With O(n) comparisons one can choose
groups making the test succeed even for η = 1. In fact a single
nonadaptive batch reads the optimum on the support. Verifying that
basis and falling back to sorting on failure gives an everywhere
correct algorithm with expected linear cost on the support.

**All orders.** The same matroids admit exact expected linear
comparisons uniformly even when h grows (section 7). This uses
small rank interactions across a *different*, public pairing.
It explains what the load test overlooks.

This is a lower bound for the **preparation criterion**. The example
says nothing against the universal linear comparison conjecture.
Even a grouping that fails the test might work in another algorithm.

## 1. A layered binary construction

Use the [translation selectors](../adaptive-tests/SHIFT_PAIRS.md) with a different
target space. Let h be a sufficiently large constant, m = 2·3^h,
k = ⌊√h⌋, and let t, the number of layers, tend to infinity.
There are m addresses (i,b), where i is a vector in (Z/3)^h and
b is 0 or 1. Addition of a shift affects only i. Work over the
binary field, writing each pair of bits as a field element in
the basis 1,ω of F₄ with ω² = 1+ω. An address corresponds to
the vector ω^b at coordinate i.

Use disjoint coordinate spaces

* W₀,…,Wₜ, each with k unit vectors at each address,
* Zᵣ and Pᵣ of m bits each for 1 ≤ r ≤ t.

Let Sᵣ map an address unit to the sum of its k units in Wᵣ.
Write mix for the binary matrix I+J with J all ones on an even
number of coordinates. Its square is I. Each mixed unit has ones
everywhere except its index.

The labels are the following columns.

1. All W units, and the mixed units of each Pᵣ (the mates).
2. In layer r, for every address (s,b) and j = 0,1,2, a selector
   with Zᵣ component ω^b u_s, Wᵣ component Sᵣ(ω^(b+j) u_s),
   and just for j = 2 a private unit in Pᵣ at (s,b). Here
   u_s(i) = ω^(s·i).
3. In layer r, at each address a and copy l = 1,…,k, a label
   Yᵣ(a,l) equal to the Zᵣ unit at a plus the Wᵣ₋₁ unit at
   (a,l). For r = 1 use the mixed W₀ unit instead.
4. The mixed units of Wₜ as a final set of labels.

The characters are a field basis by summing u_s u_{−s'} over
coordinates. The sum is 1 for s=s' and zero otherwise. Taking
both binary multipliers gives a binary basis.

The W units, mates and j=0 selectors form the first basis.
The remaining labels form a second. Project a dependence first
onto the P spaces to clear j=2, then onto successive W spaces
starting at W₀. At each step Wᵣ₋₁ clears Yᵣ, then Zᵣ clears the
j=1 selectors. The final mixed units are independent. Thus

    n = 2((t+1)mk + 2tm).

### Structural checks

The columns are nonzero and distinct by their coordinate supports
and the character basis. For cosimplicity write the second basis
in coordinates of the first. It suffices that the rows be distinct
and each have weight at least two, by the transposed representation
of the dual.

* W₀ rows have the distinct mixed patterns on Y₁ alone. Mate rows
  have the distinct mixed patterns on j=2 in their layer alone.
* A j=0 row touches exactly one j=1 and one j=2 selector at the
  same address in its layer.
* On j=1 selectors the Wᵣ rows for r ≥ 1 see the character matrix
  multiplied by 1+ω, repeated across the k copies of a given address.
  The m distinct address rows are independent. Each has at least
  one bit for each s since multiplication by a nonzero field element
  is invertible. Copies are distinguished by the individual Yᵣ₊₁
  columns, or the final mixed matrix for r=t.

For connectivity, in these same coordinates Yᵣ joins its preceding
W support to all k units at its own address of Wᵣ. The mixed W₀
supports overlap, so all W units are connected by induction.
Each j=0 row touches a Y in its layer since the change of basis
on Z is invertible. The j=2 columns join the mates, and every
other column has nonempty support. These are paths in the
fundamental graph, whose edges lie in circuits.

## 2. Where the local competition is hidden

Independently in each layer choose a uniform shift uᵣ. Present the
mates, W₀ and the selectors j = −s·uᵣ first, with fixed tie order.
Modulo the mates the selected graph identifies the Zᵣ unit at a
with Sᵣ of the unit at a+uᵣ. Indeed translating u_s by uᵣ
multiplies it by ω^(−s·uᵣ).

Process layers in increasing order. Within each layer there are m
packets indexed by a. A packet contains, in fixed internal order,

* the k units at address a+uᵣ in Wᵣ,
* then the k labels Yᵣ(a,l).

Give each packet an independent uniform digit in 0,…,q−1 where
q = ⌊m^(1/8)⌋. Process packets by digit then address. Put all
remaining labels last. All probabilities include the random digits.

Greedy takes the initial labels and all W units. These form a basis
by the same projection as before. Each Y is already spanned upon
arrival. In basis coordinates its W support is precisely the k
winners of its packet together with the indicated preceding W
support. Thus the actual exchange graph contains a complete k by k
graph in every packet. Only these edges will be needed below.

The shift can be read with two comparisons per standard coordinate
of its vector by finding the earliest of the three corresponding
selectors at b=0 (or all three comparisons in one batch). Hence
O(th) comparisons suffice to know all the packets and G. Make
each packet a public group with local price k. All remaining
exchanges go strictly forward between stages, taking the initial
set, the individual layers and the final set as stages. One
global offer uses the end gap of the winner's stage and the gap
before the loser's stage. With cost one per offer and η = 1 no
edge can be retained. Use [basis verification](../../THEORY.md#verification-and-sampling)
for the off-support safeguard.

## 3. Few probes force prices in many packets

We give the quantitative lower bound Ω(t log m) for all sufficiently
large h and t. Since h can then be fixed it gives the stated linear
lower bound. The constants in the estimates below are uniform in h,t
once the parameters of the test are fixed.

Fix an algorithm's coins. Allow at most a = ⌊γ t log₂ m⌋ comparisons,
for a sufficiently small fixed γ. There are at most 2^a possible
outputs of the preparation, including the group layouts and menus.
If arbitrary advice also chooses the output, count its bits against
the same budget. We use only the actual comparisons for certification.

Remove the endpoints of the probes, at most 2a labels. All remaining
packet edges are unverified since untouched labels do not occur on
any comparison path. Ignore every packet losing more than k/2
vertices. This costs at most 4a/k packets. The number of nonpacket
labels is 2mk + 4tm. Thus for large h,t all but fewer than δn/2
labels are untouched members of surviving packets, each with at
least k/2 > d remaining neighbours.

Suppose the preparation succeeds. Apply the [ticket
maximiser](LOCAL_LOAD.md#a-deterministic-packing-argument) to H
consisting only of these remaining packet edges. More than δn
vertices must be deficient. Thus at least δn/(4k) packets have
a deficient untouched vertex in H. Choose one unselected incident
edge at such a vertex in each of those packets. They form a matching
satisfying the insertion inequality. The short cover gives a subset
of valid offers of total cost O(n) claiming edges in at least

    ρ tm distinct packets,     ρ = δ/4.

By the product bound in LOCAL_LOAD, the total number of candidate
descriptions over all outputs, entries and affordable subsets is
at most 2^(a+O(n)). The charge includes any basis information.
Crucially there are only 2^a possible **layouts**.

## 4. Small groups seldom see the shifted pairs

Fix one layout of total incidence at most C' n. For each group
and layer separately let L count the group's packet labels in
that layer, independent of the shift. Call this occurrence small
if L < √m. Across all shifts in that layer, the number of packet
addresses witnessed by a small occurrence, counting (shift,address)
pairs, is at most L². A W label and Y label together prescribe
both the address and the only shift that can pair them, if any.

Consequently the expected number of packets seen in any small
occurrence, summed over all layers, is at most

    Σ_small L²/(m/2) ≤ 2 C' n/√m = O(t k √m).

Here seeing requires both sides. The effect of random shifts
is independent across layers for a fixed layout.

## 5. Large groups give away a digit

Fix the shifts. In a large group occurrence let a_i be the number
of its labels in packet i, so Σ a_i = L and a_i ≤ 2k. Write
N(j) for the number in packets with digits strictly below j.
For fixed j, independence gives

    E N(j) = j L/q,       Var N(j) ≤ Σ a_i² ≤ 2kL.

Call the occurrence bad if some j from 0 through q has deviation
greater than L/(4q). By Chebyshev and a union bound this has
probability O(k q³/L) = O(k m^(−1/8)). The expected number of
packets touching bad occurrences over the layout is therefore at
most O(k m^(−1/8)) Σ L = O(t k² m^(7/8)). This bound holds for
every shift vector.

For a good occurrence subtract the number of group labels strictly
before this layer from the offered winner price. That offset is
known given the shifts. If the offer serves a packet edge of digit
j then the resulting local gap p lies between N(j) and N(j+1).
Thus

    j L − L/4 ≤ q p ≤ (j+1)L + L/4.

For fixed L,p this allows at most two consecutive digits. The
decoder need not know which occurrences are good.

## 6. Count the layouts first

For a fixed layout let Xᵣ count the packets in layer r seen by a
small occurrence or touching a bad large occurrence. These counts
are independent across layers and in [0,m]. Sections 4 and 5
give Σ E[Xᵣ/m] ≤ t m^(−1/16) for large h. For z = m^(1/16),
convexity gives E[z^(Xᵣ/m)] ≤ 1 + (z−1) E[Xᵣ/m]. Multiplying
and applying Markov,

    Pr[Σ Xᵣ ≥ ρ tm/2] ≤ exp(t) m^(−ρ t/32).

Union bound over only the layouts. Choose γ < ρ/64. For large h
the probability vanishes as t grows. This step would fail if the
layouts could be private parts of the exponentially large menu.

Finally fix the shifts and one candidate description. Its claimed
packet edges and their group occurrences are fixed. For each packet
with at least one claim, use the first claim in a public ordering.
The choice depends on no digits. Outside the preceding exceptional
event, a successful description pins at least ρ tm/2 packet digits
to lists of size at most two. To allow arbitrary exceptions, guess
the set of pinned packets. Independence of the original digits gives
the following unconditional union bound given the shifts, without
conditioning on goodness or the adaptive history:

    2^(a + O(n) + tm) (2/q)^(ρ tm/2).

This tends to zero for large fixed h since k = o(log m) as h
grows. The bounds are uniform in the shifts for this last step.
This proves failure with high probability for bounded budgets.
For an expected budget truncate after a probes. Success probability
at least 1/2 then requires expected cost at least (1/2−o(1))a.

## 7. An unweighted choice that works for rank error

The troublesome k by k exchanges run through just one vector per
packet. We can ignore that vector in a rank approximation even
though the omitted graph has large minimum degree.

For a partition into blocks of size ≤ s write K for the maximum
connectivity r(A)+r(E−A)−r(E) over unions A of blocks. We give
partitions for all s ≥ 2, independent of shifts or weights.

* Pair each W unit in Wᵢ with its corresponding Yᵢ₊₁, using the
  final mixed label for i=t. Leave all selectors and mates single.
  Project away all Z and P spaces, the m-dimensional sum spaces
  im Sᵣ in Wᵣ, and the all-ones lines of W₀ and Wₜ. In the
  projection each pair consists of equal columns and the remaining
  labels are loops. Different pairs can still be dependent because
  of the quotient. For any union of blocks the two projected
  ranks therefore sum to at most the number (t+1)mk of pairs.
  Each original rank exceeds its projection by at most 3tm+2.
  Subtract the original full rank to get K ≤ 4tm+4 = O(n/k).
* For a coarser partition, site i gets Wᵢ and its paired labels,
  plus the selectors and mates indexed by i if i ≥ 1. Put
  g = 2mk+4m, the maximum site size. Consecutive sites interact
  only through the m coordinates of Z at their boundary. Every
  W and P coordinate occurs in only one site. Group ⌊s/g⌋
  consecutive sites per block when s ≥ g. The spans on opposite
  sides of a block-union cut intersect only on coordinates shared
  across its boundaries. Hence K ≤ m(t+1)/⌊s/g⌋ = O(nm/s).

Together these bounds give K = O(n/(1+log₂(1+log₂ s))²)
uniformly in h and t. Up to g use (1+log₂(1+log₂ g))² = O(k).
Above g the squared double logarithm divided by s is eventually
decreasing, and m/g ≤ 1/k. Apply [multiscale
repair](../repair/REPAIR_FRONTIER.md#a-slower-decay-of-interaction-suffices).

The **same fixed pairs** which give an effective rank approximation
need not expose the exchange positions used in the lower bound.
Thus a search limited to ruling out sparse selections by local
prices can miss useful structure already present in its groups.

## Checks and scope

[ShiftLoad.lean](../../LinearMatroid/ShiftLoad.lean) checks the small-group
address count, the integer price interval, its two-digit bound and
the product count for prescribed digit lists. The ticket bounds
use [LocalLoad.lean](../../LinearMatroid/LocalLoad.lean). The construction,
probability estimates and composition remain written proofs.

Run `python3 -B scripts/check_shift_load.py` for binary elimination on five
small instances. It checks both public bases, simplicity, cosimplicity,
connectivity and the exact W support at every shift vector.
