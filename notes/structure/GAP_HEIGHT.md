# Pay for small gaps locally and large gaps by their height

Let N be a same-rank relaxation of M with an expected linear
comparison solver for its minors, with a uniform constant. For
example impose the true ranks on a laminar family including E.
For an integer d ≥ 0 let h(d) be the maximum length of a strict
chain of cyclic flats F of M satisfying both conditions below.

* Each has gap r_N(F)−r_M(F) greater than d.
* Their nullities |F|−r_M(F) increase by at least d+1 each time,
  starting from zero before the first flat.

**Theorem.** One algorithm takes expected

    O(n (1 + min over d of [d + log₂(1+h(d))]))

comparisons on every input. Neither the threshold nor the heights
are supplied. This combines [median repair](../sampling/MEDIAN_REPAIR.md) at
d=0 and [small-nullity repair](../heaps/LAMINAR_SCREEN.md) when h(d)=0.
The intermediate choices allow arbitrarily many small errors and
a bounded number of large ones per chain, even if the largest gap
and the height of the family of nonzero gaps are both unbounded.

## Algorithm

Use a strict cheaper-first order. A call covers a weight interval
T with known cheaper set K. Work in (M/K) restricted to T. Remove
its loops. They lose and adding them to any subsequent contracted
context has no effect. Take any M-basis B of K and solve on T in
N/B, keeping only the cheapest local target rank many winners.
Write H for that truncated answer. It dominates the true local
greedy counts on every prefix because every independent set of
the target extends by B to an independent set in N.

At depth j, starting at zero, compute the local nullity

    k = |H| + |B| − r_M(B ∪ H).

* If k ≤ j, extend a maximal independent subset of H to any
  local basis. It omits k labels of H, so it falls short on
  each local prefix by at most k. Use [prefix repair](../repair/PREFIX_REPAIR.md)
  to finish in expected O((1+k)|T|) comparisons.
* Otherwise split T into two halves by linear selection. Solve
  the earlier half and solve the later half after contracting
  the whole earlier half. Return the union.

Every step uses the original relaxation with a fresh contraction
by an M-basis. The recursion is ordinary greedy splitting. An
empty or singleton active interval cannot require a split.

## A witness for a split

Let S=B∪H. Close S in M to get F and remove its restriction
coloops to get the cyclic flat D. The closure lies between the
closures of K and K∪T. It need not be the closure of any actual
price prefix. Since S is N-independent,

    r_N(F) ≥ |S| = r_M(F)+k.

Removing each coloop drops M-rank by one and N-rank by at most
one, so the gap at D is at least k.

Consider two disjoint calls in price order. The earlier D₀ is
contained in the closure of the later K and hence in the later F.
Indeed a removed loop is always in the closure of the cheaper
context, so skipped labels do not affect this inclusion. Every
circuit in D₀ remains a circuit there, so D₀ is contained in D.
For nullity ν, the later S intersects D₀ only in B since H excludes
all loops over K. Thus S∩D₀ is independent. Supermodularity gives

    ν(D) = ν(F) ≥ ν(S∪D₀) ≥ ν(S)+ν(D₀) = k+ν(D₀).

Consequently any disjoint collection of splits at depths at least
d has size at most h(d). This works even for an antichain of
calls at different depths. If sharper information is available,
the maximum size of such a collection on this input suffices.

## Accounting

At depth i the splitting calls occupy at most n labels altogether.
For i ≥ d there are at most h(d) of them, each of size at most
ceil(n/2^i). Summing until d+ceil(log₂(1+h(d))) and bounding
the tail geometrically gives the claimed bound on split sizes.
For rounding, a splitting call has size at least two, so its
size is at most twice n/2^i. The extra depth charge at each stopped
leaf counts each surviving label once per splitting ancestor.
Thus it costs at most one more copy of the split sizes. This holds
for every d simultaneously.

## Almost laminar cyclic flats

For a cyclic flat F and any laminar quota set C of actual rank,

    r_N(F) − r_M(F) ≤ |F outside C| + |C outside F|.

Indeed r_N(F) ≤ r_M(C)+|F outside C|. Thus if all but boundedly
many flats on each chain are within bounded symmetric difference
of some supplied laminar set, expected linear comparisons suffice.
Different flats can use different sets. The exceptional flats can
be arbitrarily far away. One may also use the tighter one-sided
cost r_M(C)+|F outside C|−r_M(F). This complements the
[grouped quota bound](../heaps/SPARSE_QUOTAS.md), which pays for total
differences and permits arbitrary centres.

[Lean](../../LinearMatroid/GapHeight.lean) checks the gap and spacing
arithmetic, and the full abstract tree bill with rising depth
allowance. The reduction to these hypotheses and the choice of
cyclic flats are written arguments.
