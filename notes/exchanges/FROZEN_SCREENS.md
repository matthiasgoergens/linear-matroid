# One failed screen can protect every later pass

[Overlapping screen trees](SCREEN_TREE.md) localise the failure sequence to a single highly vertex-connected region, allowing unrelated regions to run in parallel.

The [balanced path algorithm](PROJECTION_PORTS.md) bounds the cost
of a failed pass by the strength of a single marked edge. Here we
charge for the number of blocks actually affected. We also prevent
later failures from using **any** of the three contacts revealed by
a previous failure. This is cheap because the number of exposed
paths decreases geometrically in the upper bound.

## A linear regime with dense sets of third contacts

Minimise with strict prices at reference B. Write G for the optimum,
X = B−G, Y = G−B, k = |X| = |Y|. Assume the graph H of improving
exchanges between X and Y has maximum degree two. For a row z write
N(z) for its cheaper exchange neighbours in Y. Call a row marked if
|N(z)| ≥ 3. It must be common. Apply the same definitions in the
reversed dual as well.

In one orientation take a sequence of marked rows zⱼ with triples
Tⱼ ⊆ N(zⱼ) of distinct contacts satisfying

    N(zⱼ) ∩ (T₀ ∪ ... ∪ Tⱼ₋₁) = ∅.                            (1)

Let h be the sum of the maximum lengths in the two orientations.

**Theorem.** Expected O(n(1+h)) comparisons suffice. In fact only
the length of the sequence actually found matters, and below we
give a second bound sensitive to the sizes of the failures.
The algorithm needs neither the graph H nor any parameters.
Use the same verification and fallback as for balanced paths.

The order in (1) matters. The triples are disjoint, but the earlier
rows can have any number of contacts in later triples. Even a large
[packing of disjoint claws](PIVOT_CLAWS.md) need not give a long
sequence.

For example suppose the marked rows can be grouped into classes.
For class j there is a set Sⱼ of changed columns such that every
member z satisfies

    |Sⱼ − N(z)| ≤ bⱼ,       |N(z) − Sⱼ| ≤ 2.

Each triple chosen in that class contains a member of Sⱼ. Every
later row of the class must miss all those distinct members. Hence
the class contributes at most bⱼ+1 to h. A bounded sum of these
budgets suffices for linear cost. The sets can overlap. The algorithm
never learns the classes. Rows with only two contacts are unrestricted.

For a binary example take the [bidiagonal path](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect).
Choose s ≥ 3 of its columns as S. Add one extra unit row per pair
in S, putting ones in **all** of S on each such row. Entries outside
S may be added in at most two positions per row. Order all columns
first, then the extra rows, then the original rows. Triangularity
on the original rows gives the columns and extra rows as the answer.
The changed graph is the path. There is just one class with b = 0,
so h = 1. Nevertheless one can supply the complete graph on S with
distinct marked representatives, giving strength at least s−1,
and pack floor(s/3) disjoint claws. This separates the sufficient
conditions, without claiming a lower bound on previous algorithms.

## Change only the last screen

Follow [path cancellation and the triple tests](PROJECTION_PORTS.md#from-visits-to-distinct-pairs).
Keep a separate frozen set F in each orientation, initially empty.
A frozen column remains certified and participates normally in
all solves, cache updates and tests. The only exception is below.

There are g representatives with distinct keys on v exposed ports,
where v ≤ 2m for current deficit m. Skip representatives whose key
meets F in this last screen. At most |F|v are skipped by simplicity.
Let r be the number left. When r is positive, split their graph
at cuts of size at most t = floor(r/(2v)) as before. At most tv
edges are set aside.

Partition the retained edges arbitrarily into blocks of 2v, setting
aside a final short block. Screen each full block on its own key
vertices by the [lifted projection](PIVOT_CLAWS.md#lifting-the-screen-on-any-matroid).
Ask for the lifted minima together in one shared batch. The total
projected input size is linear in g, and as before the lifts need
only compare the test rows and unclassified columns. A successful
block retires at least v rows. Let f count blocks with at least
one failed lift. From each such block record one failed lift's
third contact y and the representative z that it touches actively.
Here z may be a helper in the lifted circuit. Its two key vertices
and y form a triple of active contacts. Certify every returned
winning column.

If f > 0, pick **one** recorded triple by public tie breaking and
add its three columns to F for future passes of this orientation.
The other failures do not increase the frozen set. The rows and
keys recorded across the f blocks are distinct within this pass,
even when the third columns coincide.

Why does this enforce (1)? The input C of certified columns only
grows in this orientation. Every representative has exactly its
key as active contacts in C. The key avoids F, and F ⊆ C. So its
entire N(z) avoids F. In particular every recorded triple avoids
all previously frozen triples. The same argument works after
intervening passes in the other orientation.

## Accounting for the actual failures

Let p count retirements in successful full blocks. The leftover
block has fewer than 2v representatives. Counting successful and
failed blocks separately gives

    r ≤ tv + 2p + 2(f+1)v,
    r ≤ 4p + 4(f+1)v.

For f > 0 we also have r < 2(t+1)v. Set q = min(f,t+1), or zero
when no screen runs. Including skipped edges gives

    g ≤ |F|v + 4p + 4(q+1)v.                                  (2)

Let i index all passes from zero, so mᵢ ≤ k/2^i and |F| ≤ 3i.
Thus Σ (|F|+1)v = O(k). Equivalently the potential
4(|F_total|+4)m pays for (|F_total|+1)v in a pass, taking the
total frozen count in both orientations and adding at most three.
The [visit inequality](PROJECTION_PORTS.md#total-cost) before
substitution is w ≤ a + 2b + 6u + 6g + v for w tested rows,
a direct payments, b paying pairs and u paying triples. Those
payments and p still sum to O(n). Using w ≤ n to cap the remaining
term of (2), the expected total cost is

    O(n + Σᵢ min(n, k qᵢ / 2^i)).                               (3)

As before use deterministic structural choices so all counts depend
only on the input order. At most h terms are positive, proving the
theorem. Even without bounded h, qᵢ = O(2^(αi)) for any fixed α < 1
suffices for linear cost.

## An input bound interpolating between the two tests

Use the simple pair graphs of [balanced paths](PROJECTION_PORTS.md#result).
For a set F, admit only rows whose N avoids F. Let R(F) be the
largest integer s for which one such graph has at least s distinct
marked edges each belonging to some subgraph of edge connectivity
at least s. The subgraphs can differ. Take zero if no such edge exists.

In a failing pass each of the f recorded marked edges lies in a
piece of connectivity at least t+1 **before blocking**. All its
representatives avoided F. Hence q ≤ R(F). For each orientation,
maximise

    Σⱼ min(n, k R(Fⱼ) / 2^j)

over sequences (1), where Fⱼ is the union of the first j triples
and the sum has one term per triple, starting with the empty union.
These two maxima plus n bound (3), since the j-th failing pass in
that orientation occurs no earlier than pass j. This also recovers
the previous strength bound by R(F) ≤ d. A single strong marked
edge surrounded by arbitrarily many clean edges contributes at most
one to R if it is the only possible mark.

This still permits long sequences with many simultaneous failures.
In particular unrelated dense regions with private third contacts
can exhaust one region after another. No universal linear claim
follows from the freezing rule.

[FrozenScreens.lean](../../LinearMatroid/FrozenScreens.lean) checks
the exclusion of earlier contacts, the missing-coordinate count,
the block and cut inequalities and the potential. The construction
of the triples from lifted tests and the overall algorithm are
written proofs.
