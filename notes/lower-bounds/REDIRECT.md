# Finding every available one-comparison certificate

**Update.** [Path halving](PATH_HALVING.md) predicts membership
from bounded-length actual proofs after any linear transcript.
It need not identify the labels having short proofs.

Fix the matroid, comparisons P and a hidden strict completion. A label
is live if the comparisons so far permit both outcomes. We minimise.
Unweighted work, including exhaustive searches, is free.

**Theorem.** In expected O(n) further comparisons on every input,
find exactly the live labels whose actual membership has a certificate
of length one relative to P. The certifying comparison can be between
any two labels. There is also an exact unweighted formula for the
minimum number found over completions.

This complements [mixed peeling](../boundaries/MIXED_PEEL.md). There we bound the
worst certificate size for one outcome of a label. Here we look for
short certificates on the input actually supplied, with no promise
that a short one exists on any other input.

## Redirecting arbitrary certificates

Let L be the actual cheaper prefix before x, and D(x) the set of
known strict predecessors in P. Write ↓y = D(y) ∪ {y}. The shortest
certificate for a loss of x has length

    min { |U| : U ⊆ L,  x is spanned by D(x) ∪ ⋃_{y ∈ U} ↓y }.

One direction is to compare each y in U with x. For the other,
take any certifying set Q of additional true comparisons. Keep the
cheaper endpoint of each comparison whose dearer endpoint is x or
lies in L. These kept labels form U. The union in the display,
including D(x), is contained in L, is closed under predecessors in P,
and contains every P-predecessor of x. It also contains every
Q-predecessor of x or of any label in the union, by the choice of U.
Hence a completion respecting P and Q can place exactly this set
before x. It must span x. The formula follows since |U| ≤ |Q|.
For winning use the reversed dual.

## Two batched searches

For each live x precompute all incomparable y such that

    D(x) ∪ ↓y spans x.

Use one [set minima call](../../THEORY.md#verification-and-sampling)
to find the cheapest y in each nonempty list. There are at most n
lists over n keys, so the expected comparison cost is O(n).
Compare these nominees with their targets. A cheaper nominee
certifies a loss. By redirection this finds every loss with a
one-comparison certificate. Repeat with set maxima and the dual
to find all such wins. Use the original P for both lists so the
result describes exactly the initial question. The actual
comparisons may incidentally certify additional labels.

## What progress is guaranteed?

For each possible successful test record a triple (a,b,x) meaning
that a cheaper than b settles x. For a rejection x=b, and for an
acceptance x=a. Keep both triples if both targets are settled.

Start with the directed order constraints of P. Add **reversed**
arcs b → a labelled x for every triple. The minimum number found
over completions equals

    the fewest distinct target labels whose arcs must be removed
    to leave an acyclic graph, keeping all original constraints.

Indeed any completion respects the reversed arcs of all targets
missed. Conversely, topologically sorting after a feasible removal
can report only removed targets. This accounts for shared targets
and for interactions between the two directions.

In particular it suffices to find many cycles using pairwise
disjoint sets of target labels. Even a single cycle with k arcs
yields a deterministic search for progress using at most
ceil(log₂ k) comparisons. Split the cyclic walk at opposite vertices
and keep a path whose endpoints are in the wrong order. Bisect that
path, comparing its first endpoint to the midpoint. One half still
has reversed endpoints. The final violated arc cannot belong to P.

## Where minimal prefixes overcharge

Take two disjoint rank-m uniform matroids, each on 2m labels, m ≥ 2.
Split each into halves A₁,B₁ and A₂,B₂ of size m. Know only that
A₁ precedes B₂ and A₂ precedes B₁. Every order internal to a
single summand is possible by placing the other A first and its B
last. Thus every label is live.

Every inclusion-minimal losing prefix for a label requires m
other labels from its own summand. All m are maximal there even
after adjoining the target. Indeed no opposite B is needed, and
predecessors added from the other A, if needed, lie below a B.
The dual is identical up to exchanging A and B. So every first
mixed peel costs m.

But for any b₁ in B₁ and b₂ in B₂, comparing them rejects the
dearer one. All m members of its own A precede the cheaper one.
The same reasoning in reverse accepts the cheaper endpoint of
any cross-A pair. Disjoint pairings therefore settle at least
2m labels in 2m comparisons. The guarantee is tight for the filter.
Order A₁, B₂, A₂, B₁ consecutively. B₁ loses and A₂ wins, while
B₂ wins and A₁ loses. No B₂ can certify a win with one comparison,
since its only dearer labels are in B₂, A₂ or B₁ and no one
of them brings m dearer labels of the second summand. The dual
argument excludes single-comparison losses in A₁.

This example concerns the cost of the **first** anchored peel.
Ordinary selection already solves the entire example in linear
comparisons. At an empty transcript a rank-m uniform matroid on
2m labels gives the opposite extreme, with no one-comparison
certificates at all for m ≥ 2. Finding a generally useful way to
prepare a transcript is still open.

[Redirect.lean](../../LinearMatroid/Redirect.lean) checks the prefix
construction, sufficiency and single-comparison redirection.
The cost, cycle criterion and examples are mathematical proofs.
[scripts/check_redirect.py](../../scripts/check_redirect.py) exhausts every completion and
every single comparison of small random binary instances and checks
the exact worst-case count by target deletion.

[Allowing k comparisons](PAIR_CERT.md) is equivalent to a threshold
problem on arbitrary hypergraphs, even at bounded matroid rank.

[Unreliable predecessor sets](../certificates/THRESHOLD_COVER.md) can still support
prediction when incorrect inequalities have a small vertex cover.
