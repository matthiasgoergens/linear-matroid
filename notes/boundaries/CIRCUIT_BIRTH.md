# Inserting an unordered batch into a solved matroid

[Parallel classes](../projections/PARALLEL_TREE.md) give a graphic model for every
interleaving when the incoming rows have only singleton and pair
circuits after each prefix of the old basis.

**[Discovering independent selections](../projections/PREFIX_BLOCKS.md).** On two
bases, expected linear comparisons suffice if contracting each prefix
of one leaves a sum of uniforms on a fixed unknown partition of
the other. Arbitrary proposed partitions give a computable error bound.

We know the minimum basis B of a restriction to U, as a set. We want
to add a disjoint batch C. We have the original matroid on U ∪ C.
Neither side is sorted. All priorities are distinct after tie breaking.
Only comparisons of priorities are charged.

**Theorem.** Imagine scanning U from cheap to dear. At every prefix I,
including the empty and full ones, look at the matroid

    N(I) = (M / I) restricted to C.

Let k be the largest size of a connected component in any of these
matroids, at least one by convention. Put n = |B| + |C|. In expected
O(k² n) additional comparisons we can prepare a summary answering
**all three-way choices** on C. Keep any incoming labels, contract any
others and delete the rest. Return the exact free minimum basis with
no further comparisons. The choices can be adaptive. There is no
comparison involving U − B, and the algorithm need not know k or I.

In particular a fixed bound on k gives linear expected comparisons
on every order satisfying that bound. The whole matroid may be
connected. The components on C can change during the scan. The proof
uses [shared set maxima](../../THEORY.md#verification-and-sampling). Rank
work, enumeration and output costs are not included.

## The information to remember

A circuit D on C is a minimal dependent set. As more labels of U
are contracted, D can become dependent only once. After a proper
subset is dependent, D can never again be a circuit. So the prefixes
at which D is a circuit form an interval, possibly empty.

For each circuit ever present, store its first appearance or **birth**.
A circuit already present at the empty prefix has no pivot. Otherwise
its pivot y is the next label of U whose contraction created it.
No dates or relative order of pivots are recorded.

Two facts explain why this works.

1. **A positive birth at y** is equivalent to D ∪ {y} being a
   circuit just before y, after contracting the earlier U labels
   and retaining C and y. Indeed D is independent before and
   dependent afterwards, and no proper subset can span y.
   In particular y belongs to B. Conversely a circuit through y
   has exactly this property for its other labels.
2. **For any X ⊆ C**, the optimum on U after contracting X is
   B minus the pivots of all births D ⊆ X. At y in B the greedy
   test changes exactly when y is spanned by X over its old prefix.
   Take a minimal subset of X spanning y and use fact 1.
   No old loser can start winning.

For a query, discard every record touching a deleted label. From
each remaining record form D plus its pivot if present, then remove
the contracted labels. Mark the most expensive remaining label as a
loser if the set is nonempty. Return B and the kept labels minus all
marks. Prelearn all pairs within each record to make this free.

For a pivot y this test is fact 2 with X consisting of the contracted
and cheaper kept labels. For an incoming label c that loses, take a
minimal set of contracted and cheaper kept labels spanning c over
the prefix of U cheaper than c. Together with c it forms a circuit
at that prefix. Its birth was early enough to mark c. Conversely
a mark remains sound even if the circuit has since disappeared,
because the spanning relation persists. A record wholly contracted
makes no mark. This works for dependent contracted sets as well.

## How to find the records without the scan

The endpoint circuits are known by unweighted computation. At the
start use M restricted to C. At the end contracting B has the same
effect on C as contracting U. Record the initial circuits immediately,
and put the final circuits on a list of candidates.

The key observation works **backwards**. Suppose D stops being a
circuit at the contraction of y. For each c in D, the other members
of D still span c. Prune them to a minimal support at the new prefix.
Together with c this gives a circuit strictly inside D. Before y
every proper subset of D was independent. Therefore every member of
D lies in a smaller circuit **born at this same pivot y**.

For example, take binary columns a, b, a+b as C with a,b independent,
and a separate copy of a as the next pivot. The triple is a circuit
before the step. Afterwards the singleton a and the pair {b,a+b}
are circuits. Their common birth identifies the three labels to
consider together.

Process sizes in increasing order. Try all singletons, every final
circuit at its size, and every set of the current size contained in
the union of smaller circuits born at any one pivot. The observation
proves completeness by induction. One can stop when neither a final
circuit nor a current union has size greater than the processed size.
Otherwise some smallest missing circuit would already have all its
smaller witnesses.

### Testing one candidate D

An initially dependent D is already recorded or can never become
a circuit. Otherwise choose any c in D and put X = D − {c}.
By fact 2 we know the optimum on U after contracting X, since all
the records needed have smaller size.

If that basis does not span c over X, reject D. Otherwise ask for
the maximum y of the fundamental support of c in that basis, working
over X. The support is nonempty by initial independence. This is
the first pivot at which c is spanned by X and the old prefix, since
the greedy basis spans each prefix and the fundamental support is
minimal and unique. Accept D with birth y exactly when all known
proper-subset births in D are strictly later than y. Equality also
disqualifies it. This tests minimal dependence at the first possible
appearance. At each size, batch the support maxima, then batch all
the two-element comparisons with earlier records.

## Why the groups stay small

At a pivot y consider the matroid on C and y over the preceding
prefix. All circuits through y are in its component. Removing y
from that component leaves at most k labels. To see this, if deleting
y leaves it connected, use the component bound just before y.
Otherwise contracting y leaves it connected, so use the bound just
after y.

Here is the latter argument. In the component, take the separate
components after deletion of y. Each circuit through y meets every
one of them. Otherwise y is spanned by a proper union of components
and adding it back leaves a direct sum across that cut, contrary to
connectivity. Thus no one deletion component spans y. Contracting y
preserves ranks within each, and a circuit through y minus y connects
them all. A singleton component needs no argument.

Consequently the union of all circuits born at one pivot has size
at most k. There are at most |C| productive pivots since each drops
the rank on C by one. Initial and final circuits also lie within
components of size at most k. At each of at most k sizes we have
O(2^k |C|) candidates, hence at most O(4^k |C|) tests even charging
all proper subsets for each. All within-record pairs fit the same
asymptotic count. The shared extrema bound for m nonempty sets on n
keys is O(n log(2+m/n)) expected comparisons, giving O(kn) per
batch and O(k² n) overall. Empty batches are free.

## A sufficient preparation and its limits

Suppose a comparison transcript involves only U. Every component of
N(I) is a clique on C in the [possible-exchange graph](../exchanges/SWAP_COMPONENTS.md).
Two elements in a component lie on a common circuit. Put the prefix I
first, then the rest of that circuit except the pair. Both are now
available and parallel nonloops. Thus a bounded clique number **just
on the incoming labels** suffices, even if U contains huge cliques.
The actual prefix condition can be much weaker. The [induced graph
construction](INDUCED_GRAPH.md) shows why one cannot infer a simple
graph class just from leaving these labels untouched.

A sufficient route to the general conjecture is to choose in expected
linear comparisons a batch C of at least δ times the current size
for some fixed δ > 0, with bounded expected k². Recurse on U once
and apply the theorem. The sizes decrease geometrically. For this
criterion the preparation may compare C as well, provided the actual
prefix bound holds. The condition need only hold in one polarity
because the reversed dual solves the complementary problem.

This criterion alone cannot handle all matroids. On the balanced
uniform matroid of rank r on 2r elements every batch of size at least
two becomes connected at some prefix. Moreover if U and C both have
size r, B = U is free. Contracting 0 through r−1 labels of C and
deleting the rest asks for all nonempty cheapest prefixes of U.
The summary would sort U. Thus one must sometimes exploit the fact
that only one final answer is requested. Ordinary uniform selection
already does so.

## Verification

[CircuitBirth.lean](../../LinearMatroid/CircuitBirth.lean) proves rotation
and existence of minimal witnesses, the disappearing-circuit cover
(`split`), the positive-birth equivalence (`birth`), pivot removal
(`drop`), persistent loss tests (`batchLoss`) and the edge witness
(`partners`). Enumeration, the component argument and the comparison
bound are written proofs. The [prototype](../../scripts/circuit_birth.py) defaults
to batch maxima for all priority queries. The checker uses scans for
these oracles and compares all three-way choices against greedy.

    python3 -B scripts/check_circuit_birth.py
    python3 -B scripts/check_induced_graph.py
