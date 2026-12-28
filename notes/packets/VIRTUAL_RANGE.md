# Exact conditional decisions with a large boundary

[Sharing the boundary](../boundaries/SHARED_BOUNDARY.md) forces Ω(N log N)
comparisons on N labels for a single bit about conditional regional
answers, even when ordinary optimisation takes linear comparisons.

[A sharp range obstruction](VIRTUAL_SORTING.md) forces Ω(m log R)
comparisons for even one conditional bit in a region of m labels
with winner-count range R. The full instance has Θ(mR) labels.

Fix any matroid, a transitive comparison transcript P, and a nonempty
region U of m labels. Comparisons are cheap-first with public tie breaks.
We may compare keys **only inside U**. Which U labels win in every
completion with the true U order? Which lose in every such completion?

[Adaptive shields](../boundaries/ADAPTIVE_SHIELD.md) already give both answers using
two ordinary optimisations on m keys plus overhead logarithmic per key
in the range of the outside winner count. Here we give a different
bound. Both the overhead and the sizes of the ordinary problems can
be small **even for linear range and arbitrarily many outside labels**.
Unweighted work is free throughout.

## A deterministic linear case

Draw the [possible-exchange graph](../exchanges/SWAP_COMPONENTS.md) G of P. For
each component C of the induced graph G[U], write D(C) for its
neighbours outside U. For an outside label s put

    A(s) = {u in U : u precedes s in P}
    B(s) = {u in U : s precedes u in P}.

Suppose the components have bounded size. Suppose also that the
sets A(s) over the whole boundary are nested under inclusion, and
likewise the sets B(s), **possibly in a different order**. Then
O(m) deterministic comparisons suffice for both answers. No bound on
degrees or on the size of the ground set is necessary.

More generally suppose each family can be expressed as unions of
prefixes of w public lists of distinct U labels, w ≥ 1. Lists can
overlap and have different orders. Empty prefixes are allowed. Then
the cost for arbitrary component sizes a = |C| is

    O(m log₂(2+w) + Σ_C a F(2a))                              (1)

in expectation on each input. Here F(k) bounds the comparisons per
label for ordinary matroid optimisation up to size k, for example
sorting or the [general bound](../general/FLOOD.md). Deterministically use mw
instead of m log₂(2+w) and a deterministic F. A chain of sets gives
one list by appending successive differences. A partition into w
chains therefore suffices, but allowing unions can do much better.

**Local nesting suffices in expectation.** If each D(C) separately
has nested A sets and nested B sets, the bound is

    O(m + Σ_C a F(2a)).

This allows arbitrarily many different lists and unbounded component
sizes. In particular bounded components give expected linear cost
even when the lists for different components have unrelated orders.
The key is to compress the chain **before** requesting any maxima.

## Two simultaneous extremes

In the early order put each exterior s immediately after the last
A(s) label, or at the start for an empty set. Resolve slot ties by a
public linear extension of P. The U order is the true one. This
extends P because predecessor sets grow along exterior comparisons
and every required U successor follows all the predecessors.
The late order uses the reversed construction on the reversed input.

For x in U every possible predecessor in any compatible completion
precedes x in the early order. Indeed if s can precede x then every
member of A(s) precedes x. The late order gives the opposite
inclusion. Diminishing returns therefore gives, simultaneously on U,

    early winners ⊆ actual winners ⊆ late winners.

Both extremes are legal. Thus their difference is **exactly** the
set of conditionally ambiguous labels, even though we will never
learn the full U order. Its size g(U) is bounded by the unconditional
[count range](../boundaries/CHAIN_RANGE.md) R_P(U), in turn at most
r(U) + r(E − U) − r(E) by the basis size bounds on both sides.

## How to run a scan without sorting U

Consider the early scan. Assume for now that for each C we know the
identity and relative order of the last A(s) labels for s in D(C).
Use a common bottom sentinel for empty sets. Call these keys anchors.

1. For this C alone add to P the chain on D(C) given by increasing
   anchors with the public tie break. Close transitively to get Q.
   These are **virtual** comparisons. The early order witnesses
   consistency. Never add these comparisons to the real transcript.
2. In G(P) minus D(C), C is a whole component. By the
   [separator lemma](../exchanges/SWAP_SHORE.md), in G(Q) the set consisting of C
   and its surviving neighbours is closed under possible exchanges.
   Indeed each boundary vertex has a connected neighbourhood, now
   disjoint from the boundary, so it cannot connect C to a different
   component. No other outside vertices are needed.
3. Take the [ordinary matroid](../exchanges/SWAP_COMPONENTS.md) on that closed
   set. Its greedy bits on C in the virtual order are the required
   bits. The attached labels form a known chain T. Scan T first
   with C absent, then with C contracted. By the
   [chain sandwich](../entropy/CHAIN_SANDWICH.md#early-and-late), the number
   of differing chain bits equals r(T) + r(C) − r(T ∪ C) ≤ a in
   this local matroid. Contract the common winners and delete the
   common losers on T. Neither scan compares any keys.
4. Solve the remaining ordinary problem of size at most 2a. Each
   comparison costs at most one comparison in U. A boundary key
   follows its anchor immediately, with public order among ties.
   The anchor can lie outside C or even outside the local matroid.
   It is still a usable U key.

Repeat independently for each C and reverse for the late scan.
This explains why no cost proportional to the boundary appears.
In particular the argument does not assume deleting non-neighbours
from the original matroid preserves the answer.

## Paying for anchors

For each list find all prefix maxima. Deterministically this costs
at most mw comparisons. Alternatively request at most mw nonempty
[set maxima](../../THEORY.md#verification-and-sampling) on m keys in one
batch for expected O(m log₂(2+w)) comparisons. Within each list
the distinct records are already sorted. Assign each record label
to just one of the lists in which it occurs, dropping the other
copies. Merge the resulting sorted subsequences by a balanced merge
tree in O(m log₂(2+w)) comparisons. Every desired maximum is now
the last of its contributing prefix records in this merged order.
The reverse scan uses minima. This proves (1).

## Local nesting without learning all the anchors

For the early scan choose the public tie break on exterior labels
by increasing cardinality of A(s), breaking remaining ties by a
fixed linear extension. This respects exterior precedence since
A sets grow along it. Equivalently use a full topological order
by size of the inclusive U downset, then by the fixed extension.

Within D(C) nesting implies that this public order is already the
virtual chain. A smaller set cannot have a later maximum. Equal
maxima, even of strictly nested sets, use exactly the public order.
No comparison between distinct components' anchors is necessary.

We can now perform steps 1–3 for **every** C with zero comparisons.
For each surviving chain label request the maximum of its A set
unless empty. In total there are at most Σ_C a = m requests.
One batch of set maxima suffices in expected O(m) comparisons,
after which step 4 works unchanged. Reverse for B, using its own
tie break. This proves the local bound. Either direction can be
used alone or combined with the list method in the other direction.

For instance give each of m singleton components its own permutation
of the other m−1 U labels. In a direct sum of rank-one groups put
one U label in each group and one exterior competitor there for
every prefix of its permutation. Require exactly that prefix as
its U predecessors. Each competitor can exchange with its group's
U label immediately after its required prefix. There can be
quadratically many distinct sets (take cyclic lists starting just
after the group's label). The proof requests at most m maxima in
a scan. This particular example also simplifies directly since the
competitor with the empty prefix can always go first.

## A test case and the remaining problem

Take m disjoint rank-one groups, each with one U label uᵢ and L
outside competitors. Give every competitor in group i exactly the
U predecessors u₁,…,uᵢ₋₁ and no successors. The transcript is legal.
Each uᵢ can exchange with each of its L competitors by putting the
required U prefix first. Thus even the boundary of one singleton
can be enormous. The count range is m, witnessed by taking U first
or releasing one competitor just before each successive uᵢ in
increasing index order. Yet the early scan loses uᵢ precisely
when uᵢ is a new maximum of the U prefix through i. The late scan
wins every uᵢ. For decreasing U order only one bit remains open.
This illustrates the conditional query, not a lower bound on
other methods or a hard instance of ordinary optimisation.

For any partition into regions, use these tests independently with
the original P, contract all certified winners and delete all
certified losers. The true optimum survives on a minor of size
Σ_U g(U). We may even compute only one side for selected regions
and retain all labels without certificates. A preparation of every
minor with expected linear total cost including the scans and
expected residual size at most (1−δ)n for fixed δ > 0 would prove
the desired linear bound by recursion. We do not have such a
preparation. With no comparisons on a connected matroid G is a
clique, and singleton regions leave every bit open.

[Lean](../../LinearMatroid/VirtualRange.lean) proves the simultaneous
endpoints for the proxy orders, the public chain comparison under
inclusion, and the reduction to an ordinary
matroid confined to C and its boundary. Anchor existence is in
[VirtualSplit](../../LinearMatroid/VirtualSplit.lean). The comparison
accounting and the recursive criterion above are written arguments.
