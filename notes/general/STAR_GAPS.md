# Localising exchanges while leaving a few competitors per row

[Chunk prices](CHUNK_PRICES.md) extend the iterated-logarithm dependence on packing size to arbitrary excluded direct sums.

Fix k ≥ 1. Write t ≥ 1 for an upper bound on the number of copies
of the (k+1)-element circuit that can occur **together as a direct
sum in a minor**. Put H(t) = 1 + log* t. We can find a minimum basis
on every input in expected

    O_k(n H(t) log₂(2H(t)))

weight comparisons. The same holds for cocircuits by duality.
Break ties publicly. Structural searches can take exponential time.

This improves the dependence on t in [circuit prices](../prices/CIRCUIT_PRICES.md)
and extends [gap localisation](GAP_LOCALIZATION.md) beyond parallel
pairs. For k = 2 we may have arbitrarily many disjoint parallel
pairs. A sample can easily miss both endpoints of most such pairs.
We leave a few edges per target unresolved throughout the argument.

The more general algorithmic point is that we can afford a linear
number of incidences between **blocks of rows and individual outsiders**.
Even a complete bipartite graph inside a block is cheap by this measure.

## Predicting from lists of competitors

Minimise in a matroid on m labels. Given a basis B, suspend h₀
outsiders by deletion. Partition r of the basis labels into disjoint
sets U. For each U give a list X(U) of outsiders including every
unsuspended y cheaper than some b in U with B−b+y a basis. Suppose

    r ≥ αm,    Σ |X(U)| ≤ Km,    |U| + |X(U)| ≤ s.

Here α > 0 and K are constants. Reuse of an outsider is allowed.
In a round, for every U contract B−U and restrict to U and its
listed unsuspended outsiders. Nominate the minimum basis of this
projection, of size |U|. Let W be the union of nominees.

**Every nominee wins after the suspensions.** At the greedy test
of x in the projection, any omitted cheaper live outsider y has
fundamental support entirely in B−U and rows of U cheaper than y.
Thus y is already spanned. Restoring all these y preserves the
rank gain, as does undoing the contraction by diminishing returns.
This includes nominees that happen to be outsiders. Consequently
W is independent and at most h of its labels are wrong in the
original problem, where h is the current number suspended. Indeed
all original winners surviving deletion still win, and B remains.

Suspend all nominated outsiders and repeat. Write w for |W| and
L for the remaining number of list incidences. Each round satisfies

    r + L_next ≤ w + L,       h_next ≤ h + w.

Each basis nominee is counted once. Every other nomination uses a
distinct incidence which disappears. Take d > 2K/α rounds, so some
round has w > r/2. For z = max(0, max_round(w − 95h)) we have

    w_i ≤ 95h_i + z ≤ 96^i (95h₀ + z),
    z > r/(2·96^d) − 95h₀.

Choose the best round, allowing an empty prediction. When h₀ is
small enough this gives linear positive score. The cost using the
[general solver](FUTURE_TREES.md) is O_{α,K}(m H(s) log₂(2H(s)))
in expectation. We need no bound on the number of rows that share
one competitor.

## A graph lemma

Consider a menu of at most 2^O(m) bipartite graphs on m labels.
The sides may vary. In a fixed true entry all edges go from cheaper
sources to dearer targets. A k-star consists of one target with k
source neighbours. In each graph at most t vertex-disjoint k-stars
can be chosen with no edges between different stars.

For any fixed ε > 0 we can spend expected O_{k,ε}(m) comparisons
to partition the labels publicly into blocks of size O_{k,ε}(t⁴).
After removing an exceptional set of expected size at most εm,
each remaining target of the true entry has at most **2k−1**
sources outside its block whose edges are still uncertified.
The true entry is fixed before sampling. The exceptional labels
and residual edges need not be disclosed.

### First chain

Choose a small constant η > 0 and sample independently at
p = 1/(⌈1/η⌉ t²). Let a be the sample size. In the induced graph
mark the last k neighbours per target in true order, or all if
fewer. Use the [circuit price code](../prices/CIRCUIT_PRICES.md)
on the sample. Its proof needs only the induced star bound.
The log menu size including the entry is O_k(m+a log₂(2+t)).

Apply [price chain search](../prices/PRICE_CHAIN.md) at depth
⌈A/p⌉. For any desired constant δ > 0, taking A large enough gives
expected O(m) comparisons and E Z ≤ δpm exceptional sampled labels,
since p log₂(2+t) is bounded. On every unmarked sampled edge x → y
avoiding these labels the sorted chain C has x ≤ u < v ≤ y.
In particular a sampled (k+1)-star inside an open chain gap must
contain an exception. We pay separately for all of C, at most pm
labels in expectation.

### A cheap second menu

On the nonchain graph mark afresh, using the last k neighbours Tᵢ
of each target i. Write slot(x) for the number of cheaper members
of C. Send the entry and the multiplicities of sources in the Tᵢ.
These cost O_k(m) bits. Among assignments of the prescribed sizes
the true tuple uniquely maximises total strict rank, so the counts
determine the tuple by free search.

Use targets with at least k neighbours. Put an arc i → j for i ≠ j
when Tᵢ meets the neighbourhood of j. Independence number is at most
t since independent targets give mutually separated stars. Write
[lᵢ,uᵢ] for the range of slots of Tᵢ. An arc implies lᵢ ≤ uⱼ.

While vertices remain, choose j of minimum uⱼ. Assign uⱼ to j and
all its remaining in-neighbours and remove them. Each assigned
price lies in its interval. Among ties prefer indegree at least
D = ⌈log₂(2+t)⌉ whenever possible. The decoder needs no slot data
beyond the nondecreasing assigned values, sent in unary differences.

* At indegree b there are at most (2b+1)t choices among vertices
  of indegree at most b. Every induced subgraph on these vertices
  has average undirected degree at most 2b, so greedy independent
  selection proves the count. Send b in unary and an index.
  For b ≥ D this costs O(b+1), paid by the removed vertices.
* At the first low pivot of a given slot all remaining targets
  with that upper slot have indegree below D. At most (2D−1)t
  such vertices remain. Thus at most this many low pivots occur
  per slot, each costing O(D) bits.

With c = |C| > 0 the cost is O_k(m + ctD²) bits. For c = 0 all
prices are zero. The expected cost in bits is O_k(m) since c ≤ a.
Give each source the minimum price of targets where it is an
unmarked neighbour, defaulting to c. On every unmarked edge,

    slot(x) ≤ price(x) ≤ price(y) ≤ slot(y).

Use [the two boundary tests](GAP_LOCALIZATION.md#2-pin-the-slots-that-can-still-interact)
after probing this menu at price and price+1. In expected O(m)
comparisons, apart from ηm exceptional labels, every unmarked edge
still reversible has both endpoints publicly fixed to the same
slot. Group such fixed labels by slot and leave others singleton.

### Discarding large buckets

In a true order interval count the maximum number j of disjoint
k-stars, now **allowing chords**. For any fixed packing with pj
large enough compared with t, the sample contains disjoint
(k+1)-stars on its vertices numbering at least γpj except with
probability at most 2 exp(−γpj), for a constant γ > 0 depending
only on k.

Indeed activate each star meeting the sample. Except with probability
exp(−pj/8), at least pj/2 activate. Retain one uniformly chosen
sampled vertex per active star. Conditional on the active indices
these are independent uniform choices among k+1 vertices.
On active indices put i → j for distinct indices if any source of
star i meets the centre of star j. Independence number is at most t.
Greedily pack disjoint bundles of a centre index with k+1 incoming
indices. At most (2k+1)t indices remain by the degree argument.
For pj ≥ 4(2k+1)t there are at least pj/(4(k+2)) bundles.
Each realises a sampled (k+1)-star with probability at least
q = (k+1)^(−k−2), by retaining the centre and one designated
source per incoming index. These events are independent, using
bundles chosen before the auxiliary vertex choices. The binomial
lower tail suffices with γ = q/(32(k+2)).

Set J = ⌈A'/p²⌉. Before sampling, for each start position and
j ≥ J fix the shortest interval from there with packing size j,
if it exists, and one packing. Pay j for every failed test.
For sufficiently large A' the expected bill is at most

    m Σ_{j≥J} 2j exp(−γpj) ≤ ηm,

by the geometric tail O_k(p⁻² exp(−γpJ/2)). For each actual open
gap with packing size j ≥ J its test at the gap start fits inside
the gap. Success charges γpj distinct sampled exceptions there.
Hence the expected sum of these j is at most ηm + E Z/(γp).
This handles adaptive gaps, including the two exterior gaps.

Split buckets larger than ⌈1/η⌉ J into singletons. The corresponding
gaps with packing size below J contribute at most ηm more in sum.
In each discarded bucket remove all vertices of a maximal disjoint
k-star packing. This costs at most k+1 times the gap packing size
and leaves at most k−1 internal neighbours per remaining target.
Together with k marked edges this proves the claim. Take δ = γη
and (2+3(k+1))η ≤ ε.

## Returning to matroids

Use all candidate bases as the menu, orienting exchanges from basis
members to outsiders. Separated stars give a direct sum of circuits
by contracting all other basis members and deleting all other outsiders,
as in [the rank argument](../prices/CIRCUIT_PRICES.md). This applies
on every minor. The true optimum supplies the true entry.

Search freely for a basis and smallest exceptional set satisfying
the graph conclusion, counting known backward edges as uncertified.
The optimum bounds the expected minimum. Reverse the order and take
the dual. The original targets are now rows. Ignore exceptional rows
and suspend exceptional outsiders. Group remaining rows by public
block. List every live outsider in the block plus the uncertified
external alternatives of those rows. Thus K = 2k suffices and
s = O_{k,ε}(t⁴).

For precision, if corank is below m/192, predict an arbitrary basis
in the original orientation. Otherwise use α = 1/384 and d > 2K/α.
Retry the graph construction until exceptions number at most
τm, where τ = α/(400·96^d) and ε = τ/2. Each fresh trial succeeds
with probability at least half. We have r ≥ αm and h₀ ≤ τm, so
the chosen independent prediction has score at least αm/(4·96^d).
Force it and repeat on the minor, returning to the original polarity.
By [accumulation](../certificates/NOISY.md#accumulating-guesses)
mistakes add. In fact with 95 the bound including a terminal call
is at most (n−m_terminal)/95 + m_terminal/192 ≤ n/95.
Total active volume is geometric. Fresh three-child repair gives
the stated exact bound. For a dual minor, complement a prediction
made in the original orientation. No exclusion in both polarities
is required.

## Verification and limit

[Lean](../../LinearMatroid/StarGaps.lean) checks restoration of
spanned labels, nomination given the span condition, and progress
from the two round inequalities. [The checker](../../scripts/check_star_gaps.py)
tests the second menu. The graph sampling proof and composition
into a solver are written arguments. With t proportional to n
the theorem recovers the general rate. It leaves open how to
handle many independent stars of every fixed size at linear cost.
