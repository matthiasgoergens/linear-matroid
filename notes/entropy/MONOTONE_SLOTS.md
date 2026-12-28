# Many copies of one shuffle, in arbitrary monotone layouts

Draw a uniform permutation of k names. Name i has b_i copies, with
arbitrary positive multiplicities fixed before the draw. Output
one pass through the permutation with every first copy, a second
pass with just the names having a second copy, and so on. A copy
is a distinct ground-set label. Its matroid role can be unrelated
to the other copies.

**On every matroid this costs O(n) expected comparisons**, where
n = Σ b_i. The comparison tree can be made correct on all inputs.
There is no bound on the multiplicities. The tree need not learn
the permutation, the copy structure, or even which labels are
first copies. Structural computation is free.

This answers the repeated-shuffle question in Section 24.5 of
[the handoff](https://github.com/matthiasgoergens/linear-matroid/blob/wild-labels/FOR_CODEX.md)
when the structure is known or cheaply hidden. The [span bound](../packets/PACKET_SPAN.md)
can charge nearly n log k bits here. An alternative for the simple
known-pass case is to solve separate interval minors when the sets
in the passes are known. The result below also allows interwoven
passes, hidden memberships and layouts selected after the shuffle.

## 1. The model

Given Z there are k packets with known internal lists. Let σ assign
the packets bijectively to indices 0 through k−1. A word W of length n
in these indices specifies the layout. The u-th occurrence of j
is occupied by the u-th member of the packet at j. The multiplicities
must match. The triple Z,σ,W can have any joint law with this property.
Only the law and matroid are supplied. Put

    D = E_z [log₂(k!) − H(σ | Z=z)],
    B = n + D + H(W | Z).

For size b, consider the ordered list of indices with multiplicity b
in W. For 1 ≤ u ≤ b let f_u(j) be the full position of the u-th
occurrence of index j. Let c_b be the maximum, over these rows and
all cuts y, of the number of changes of the bit [f_u(j) < y] along
the list. Put

    R = Σ_packets i log₂(2+c_{b_i}).

**Theorem (written proof).** An exact tree has expected cost

    O(B + I(Π ; Z) + E R),                                    (1)

where Π is the realised label order. In particular monotone rows,
increasing or decreasing separately, give R = O(n). Even 2^b
changes per threshold in rows of size b are affordable. For the
opening example W follows from the ordered multiplicities. They
form a composition of n, so H(W | Z) ≤ n. The same bound up to
a constant holds for any exponentially sized menu of layouts.
A uniformly shuffled name list independent of the given grouping
has D = 0. As always a large hidden description can still have
small mutual information.

The proof uses two different summaries of one unknown index.
To answer prefix searches we count how many different vectors can
occur. For the terminal sort we locate a short binary prefix that
excludes the actual positions of neighbours from the corresponding
ranges. Neither summary has to be found explicitly.

## 2. The stopped paths

Use the [hidden packet client](../packets/HIDDEN_PACKETS.md#1-the-algorithm).
For packet i let t_i count levels at which some member is queried.
By [the actual external exchange bound](../packets/PACKET_SPAN.md#2-charge-one-actual-exchange-per-packet),

    E Σ_i t_i = O(B).                                         (2)

That proof needs only a word translating packet indices and internal
positions to label positions. Indices need not be in first-appearance
order. In particular a short full-rank offset to an external witness
recovers the index at the decoded position in W.

Let C be the anchor draws, shift and sorted anchor data, and T the
terminal paths. Given C,Z,W send the actual global ranks of the
O(√n) anchors for O(n) bits and all t_i in unary. The anchor ranks
make the depth-t cell a nondecreasing function of full position
with at most 2^t values. For a packet i of size b, as its candidate
index runs down the list, the vector of t_i-bit prefixes for all
its labels takes at most

    1 + b c_b (2^t_i − 1)

distinct values. Each change crosses at least one cell boundary
in one row, and every row crosses each boundary at most c_b times.
Send the index of that vector in a canonical enumeration. Truncate
as required when replaying the client. Thus

    H(T | C,Z,W) ≤ O(B + E R).                                (3)

Use bits of the shifted sample counts, with repetitions allowed
in the sample, exactly as in the client. No actual global ranks
are queried for this analysis.

## 3. Sorting the terminals using short prefixes

Given T and C, request all comparisons internal to each terminal
component. Write Y for their answers. For a packet i count the
incident cross-packet requests with multiplicity as d_i.
A terminal touching i has size at most 2^t_i unless i ran to
the cap. In that case log₂ n ≤ 2t_i. Hence

    Σ_i log₂(1+d_i) = O(n + Σ_i t_i).                          (4)

Indeed d_i ≤ b_i times the largest such size. Sorting terminals
by learning their complete orders would be too expensive if we
charged every label separately for its rank. We compress the
answers jointly.

Write each packet index in L = ceil(log₂ k) bits, allowing L = 0.
An index prefix gives for each member x a closed interval I_x
from the minimum to maximum of its possible slots in W. Consider
all indices of the right multiplicity with this prefix. For each
packet i choose the shortest prefix length l_i for which

    for every incident request x,y with x in i and y outside i,
    the actual position of y lies outside I_x.

The full index always works. **The intervals at opposite ends
need not be disjoint.** Suppose x actually precedes y. Since I_x
contains x and excludes y it ends before y. Since I_y contains
y and excludes x it starts after x. In particular the left
endpoints have the correct strict order. The converse follows by
symmetry. Thus the prefixes determine every requested comparison,
with internal ones already known from Z.

For example take W = 0,1,0,2,1,3,2,3 and compare the first copy of
index 0 with the second copy of index 3. In zero-based positions
the two empty-prefix hulls are [0,5] and [2,7]. They overlap, but
they exclude the respective opposite positions 7 and 0.

## 4. Why the prefixes are short

Put U = Σ_i l_i. For each positive length the prefix one bit
shorter failed on some incident edge x,y. Knowing that edge,
the actual slot of y, and the failed length leaves at most
1+c_{b_i} possibilities for the failed prefix. Indeed the same-size
indices split into consecutive prefix cells. A failing cell
contains either an exact occurrence in x's row at y's slot, or
two adjacent indices of that row straddling that slot. There is
at most one equality in the entire row, and each other failing
cell uses a distinct threshold crossing. For strictly monotone
rows there is at most one failing cell altogether.

To bound E U, encode **σ** given Z and the independent sampling
coins. Send W, sorted anchors and T by conditional codes. Their
combined expected length is O(B + E R) by (3). Colour packets
red and blue so that failed-prefix witnesses from red to blue
carry at least U/4 weight, counting l_i. A fair cut has that mean.
Send colours and the set of selected red packets in O(n) bits.

For unselected packets send the L-bit indices literally. All blue
slots are now known. For a selected packet send

* its witness edge among d_i possibilities, in public ID order,
* l_i by a self-delimiting integer code,
* the choice of failed cell among the possibilities above,
* the remaining L−l_i+1 bits of the index.

These fields recover every index. The edge list is known from
T,C,Z. The failed length cost is at most l_i/8 + O(1) by a
logarithmic prefix code. Thus the expected length is at most

    E[kL] − E U/4 + E U/8 + O(B + E R),

using (2) and (4). It is at least H(σ | Z) since the sampling
coins are independent. As kL ≤ log₂(k!) + O(k), we get

    E U = O(B + E R).                                         (5)

In particular the graph was allowed to depend on the input.
Sending the stopped paths **inside** this code is essential.

## 5. Finish

Equations (3) and (5) give H(T,Y | C,Z,W) = O(B + E R).
For Y send the lengths in unary and the prefixes themselves.
The [path simulator](../channels/STOPPED_PATHS.md) learns T, and one can
[sort by posterior insertion](../pivots/FORECAST_CODE.md#2-use-the-code-without-receiving-it)
on the concatenation of all terminal orders, charging O(n)
plus conditional entropy of Y. Inter-terminal comparisons in the
artificial concatenation are free. Ignore private lookahead.
Since T,Y are functions of Π given C,

    H(T,Y | C) ≤ I(Π ; Z) + H(W | Z) + H(T,Y | C,Z,W).

Here conditioning on sorted anchors after independent sampling
only spends information about Z. This proves (1) by averaging,
using full sorting on null histories. The resulting tree is exact
on all orders. The proof gives no efficient prior computation.

[Lean](../../LinearMatroid/MonotoneSlots.lean) verifies the two-sided
interval decoder, uniqueness for monotone rows, the change witness
and prefix absorption. [Finite checks](../../scripts/check_monotone_slots.py)
exercise both monotone and shuffled layouts. The comparison-tree
and entropy proof is mathematical.
