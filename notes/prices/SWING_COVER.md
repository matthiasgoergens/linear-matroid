# A hidden cover of easy insertions suffices

[Interleaving insertion and peeling](SWING_PEEL.md) lets a hidden set of
cheap insertions be omitted from both circuit width counts.

Minimise on any matroid with a known strict comparison order P and
public tie breaking. Count additional weight comparisons. Let E be
the [possible exchanges](../exchanges/SWAP_COMPONENTS.md) under P.
For any set W write σ(W) for the largest [simultaneous switch](../lower-bounds/SWING.md)
inside W, measured in the full problem. It can be zero.

**Theorem.** Fix an input order. Suppose there exists a set G of g labels
missing at most O(n) edges of E, counting edges with neither end in G.
Split G in true order into consecutive blocks W of size t, clipping
the last. Suppose for dyadic t ≤ g and fixed A, ε > 0,

    Σ_W σ(W) ≤ A g / (1+log₂ t)^(3+ε).

Then a single Las Vegas algorithm solves the whole instance in
expected O_{A,ε}(n) comparisons. The algorithm knows neither G, its
order, the blocks nor the parameters. G can depend on the actual
input, and no hypothesis is required on later minors.

[Insertion bands](SWING_BANDS.md) give a weaker exponent requirement
of 1+ε when nearly all labels qualify. Here arbitrarily many labels
can be exceptions provided their induced exchange graph is sparse.
The approach is to race two insertion searches and preserve the work
paid for by each endpoint across all its different partners.

## A single sorted sample

Run the [budgeted insertion algorithm](SWING_BUDGET.md) once on all
labels in a random permutation with price one. Here are the details
needed for the new use of its sample. Maintain a sorted chain S.
Use all public rules naming x on subsets of S+x. A first rule
guarantees x wins if first in the subset, a last rule that it loses
if last. Enumeration over extensions of P finds all rules for free.
Singleton rules settle immediately. Otherwise compare x against
the latest minimum of the other keys in first rules and the earliest
maximum in last rules, ignoring missing thresholds. On success
record the certified decision and drop x.

On failure let f be the distance in gaps to the closest finger.
The fingers are both ends and the gaps immediately after the
thresholds. Put c = ceil(log₂(1+f)). Draw an independent integer
ticket K with Pr[K ≥ i] = 1/(1+i) through the largest possible c,
capping there. Insert x if c ≤ K and otherwise set it aside.
Membership in each radius 2^K−1 range costs at most two comparisons
to its endpoints. On admission use exponential search from the
fingers to pay O(1+c). Since c is fixed before reading K the
expected cost is O(1) per arrival.

For analysis give any set-aside label x the following **hidden**
price. At its arrival let D be the least span, in the full true
ground order, of a rule naming x using the then present anchors.
Span counts both endpoints. Use n if no rule exists. Set

    p(x) = ceil(log₂(1+D)).

Give every other label price zero. Crucially at **every later time**
if x is still out and fails its membership tests, a finger is within
D gaps. The old rule remains available, its threshold is within the
old ground span, and a tighter failed threshold can only be closer.
Without a rule the end fingers suffice. Using distance in the old
sample alone would not justify this conclusion.

## Race on uncovered edges

Each set-aside vertex starts with counter zero. While there is an
untested initial edge with both ends still set aside, compare that
pair directly and mark it tested. Give each endpoint one more unit
on its own counter. At counter j repeat the membership tests against
the current S. On success remove the label with its certified bit.
Otherwise test the four ranges of radius 2^j−1. If one succeeds
insert the label in S by binary search within that range. On failure
keep the counter for the next partner. The probes cost O(1) per
endpoint per step and the successful search costs O(j) once,
paid by the accumulated counter. A label takes at most p(x) units.

Stop and recompute the possible exchanges using all comparisons.
Certified labels are isolated. Both S and the remaining set-aside
labels have no internal edges, the latter by the direct tests.
This leaves a bipartite graph, hence a matching by
[link connectivity](../exchanges/SWAP_LINK.md). Compare it and use
any extension.

For **every** G, charge each step to one endpoint in G if possible,
otherwise to the directly tested edge. Even a label that meets
different partners has just one counter. Thus after the sample
the cost is bounded pathwise by

    O(n + min_G (|E[V−G]| + Σ_{x in G} p(x))),

where V is the ground set. This is a cover chosen in hindsight with
a unit penalty per missed edge. The minimum here may even depend
on the sample. We use a fixed G for the following expectation bound.

## Why the hidden prices are small

For dyadic k = 1,2,4,... below ceil(log₂(1+n)), partition G however
desired into sets W each of full true span at most 2^k. Define

    F_k = Σ_W min(|W|, sqrt(k |W| σ(W))).

We claim an overall expected comparison bound of

    O(n + |E[V−G]| + Σ_k k F_k).                              (1)

First recall the [band estimate](SWING_BANDS.md#count-just-one-band).
The expected number of failed arrivals in G with k < c ≤ 2k
is O(F_k). We need an extra estimate because even an arrival cheap
in the sample can have high ground span.

In one W, count failed arrivals with c ≤ k but with **no** rule
naming them inside W using earlier anchors. This event is determined
before the arrival's ticket. Mark those also having K ≥ k, so the
expected marked count is exactly 1/(1+k) times the expected count.
Every marked arrival is inserted. Conditional on the b labels in W
with K ≥ k, their order is uniform. The marked subsequence has
no rule for any term using itself and earlier marked terms.
On any fixed r-label support there are at most σ(W)^r such orders,
since at most σ(W) labels can be last by the
[extremal rule lemma](SWING_INSERT.md#two-tests-against-a-sorted-list).
Hence the probability of at least r marks is at most

    binom(b,r) σ(W)^r / r! ≤ (9 b σ(W) / r²)^r.

Summing this tail gives expected O(sqrt(b σ(W))) marks, zero
when σ(W) = 0. Average over b of mean |W|/(1+k) and multiply
by 1+k. With the trivial bound |W| this costs O(F_k) across W.

Now p(x) > k+1 implies no rule inside its W at arrival.
For c ≤ k use the new estimate. For c > k sum the old band
estimates over dyadic j ≥ k. Thus the expected count above k+1 is
O(Σ_{j≥k} F_j). Summing dyadic price tails multiplies F_j by at
most a constant times Σ_{k≤j} k ≤ 2j. This proves (1).

For the stated theorem take k ≥ 2 and t = 2^(k/2). If g < t use
singletons, costing at most g ≤ n/2^(k/2). Otherwise take the
blocks in G. Split those exceeding full span 2^k into singletons.
Their total size is at most nt/2^k by disjointness of their spans.
The rest contribute by Cauchy–Schwarz at most

    sqrt(k g Σ_W σ(W)) = O_{A,ε}(n / k^(1+ε/2)).

Consequently Σ_k k F_k is linear by dyadic summation.

## Limits and checks

For the general conjecture it would suffice to prepare such a
transcript in expected linear comparisons. We have no universal
preparation. At the empty transcript of a balanced uniform matroid
the graph is complete and every set of at most half the labels can
switch, so this condition cannot simply be assumed.

[Lean](../../LinearMatroid/SwingCover.lean) checks the final matching
from a bipartition, radius implication, charge bound given the
counter invariants and the arithmetic of the ticket transfer.
[Earlier Lean lemmas](../../LinearMatroid/SwingBands.lean) check the
subsequence counting bounds. The algorithmic and probabilistic
composition is a written proof. The [finite checker](../../scripts/check_swing_insert.py)
reaches every pilot admission path on twelve small binary examples.
For the race it checks prices using the final pilot witnesses,
which can only reduce span, checks the bill against every subset,
and enumerates legal extensions for the final matching step.
