# Pay only for components that still need an address

[Arbitrary stopping depths](RELAY_FOREST.md) allow an early stop at
one label while deeper requests still use paths through it.

Think of searching for prices among sorted pivots. Some prices are
already located. Others we may never need. Can a label of the second
kind help us search for another price without paying for its own
search? Yes, even if we discover the requests one by one.

## The search theorem

Fix an n-element matroid and break weight ties by ID. Each label
has an H-bit address, nondecreasing in the true order. Assume an
address threshold test costs at most one comparison, as for the
number of sorted pivots preceding a label. We know the addresses
on A. A client requests whole addresses, possibly adaptively.
Write T for the distinct requested labels outside A on this run.

At depth d group by the first d bits. For each group contract
all earlier groups and restrict to this group. Write c_d for the
number of connected components of those minors meeting T and
missing A. Include singleton components. Then one deterministic
algorithm answers all these requests in

    O(n + Σ_{0 ≤ d < H} c_d)

comparisons. We charge separately for obtaining the pivots, initial
information and any comparisons the client makes itself. Computation
without weight comparisons can be exponential or worse.

Example. If every requested label is connected to a known address
inside its penultimate prefix, every c_d in the sum vanishes.
There may still be arbitrarily many components elsewhere. Conversely
g independent parallel pairs can each lie in one of 2^H external
pivot gaps, both members together. Request one member of each pair.
Here c_d = g and the 2^(Hg) possible answers require Hg comparisons
in the worst case. Knowing one member's address in each pair removes
all these charges on those inputs.

## Two passes through a hidden forest

We describe the answer using the true order. No description is
given to the algorithm. Start with the [prefix forest](../general/SPLIT_CODE.md#counting-transcripts)
F of the optimal basis. Its edges are winner-loser exchanges.
The basis and forest together take at most 4n bits. Briefly, take
the first minimum spanning forest with edge costs given by differences
of increasing potentials. Read the address digits in base four,
multiply by n and add the zero-based true position. Equal forest
degrees give equal costs by bipartiteness, so unary degrees suffice.
Internal edges of any d-prefix cost less than edges crossing prefixes
at that depth. Hence keeping edges with common prefix length s ≥ d
gives exactly the components of the slice minors. This last fact
also uses that restricting the fundamental graph to a consecutive
interval gives the fundamental graph after contracting earlier labels.

Send T as a bit mask. Call A ∪ T the terminals. Process F in order
of decreasing s, breaking ties publicly. We do **not** send this
order. Two bit masks on the publicly enumerated edges suffice.

1. Start with all anchors A joined through a dummy vertex. Keep
   edges joining distinct components. Remove the dummy and its
   incident edges. In the remaining forest K every tree contains
   at most one anchor. At any threshold d a skipped edge with s ≥ d
   had both ends connected to anchors by already kept edges, since
   F was acyclic. Thus every unanchored component at d survives
   intact and every piece of an anchored one still has an anchor.
2. Repeat on K with **all terminals** joined through the dummy.
   After removing the dummy, contract the edges kept in this pass.
   Discard trees without terminals. Each contracted node contains
   exactly one terminal. Indeed two terminals could never merge,
   and a component without a terminal could have no skipped incident
   edge. The skipped edges now form a forest D on the terminals.
   Give each such edge its original s.

Why can we contract once for every resolution? Each skipped edge
already had both ends joined to terminals when it was skipped.
The two attachment paths use only edges with lengths at least s.
Thus every live edge of D lifts to a live path in K. Conversely
every live path between terminals in K projects to a walk in D
after contracting, even if some other contracted edges are dead.
So D at depth d has **exactly |A| + c_d components**. Its topology
is recovered from the masks alone.

## How many bits?

For each edge of D send H−s ones and a zero. If s < H, also send
whether its terminal endpoints differ at bit s+1. The attachment
paths may flip the bit again. For example the path with addresses
00, 10, 01 splits immediately but its endpoints agree initially.

At depth d < H, use each anchor's next bit and send one seed bit
for the least ID of every unanchored component. Propagate along
live edges. When s > d copy the bit, and when s = d use the extra
bit to decide whether to flip. This gives every requested word.

Deleting an edge of a forest adds one component. Consequently

    #{edges of D with s < d} = c_d − c_0,
    Σ_edges (H−s) = Σ_{d=1}^H (c_d − c_0).

Thus unary ones and seeds together cost at most n + 2 Σ_{d<H} c_d.
All remaining fields have linear total length. The code is
self-delimiting since the masks and lengths determine the seed count.

Give each valid description mass two to the negative of its length.
On a fresh request retain only descriptions including that label
in T, then try a weighted median address. Two threshold comparisons
test equality and give the side of a miss. Each miss halves the
remaining mass. Retain the matching descriptions on success and
cache the answer. The description for the eventual request set
survives throughout, even if requests depend on previous comparison
outcomes. There are at most n successful searches. This proves the
bound without knowing the profile, the requests or the optimum.

## Consequence for exact optimisation with hidden exceptions

There is also an application with **no pivots**. Take H = ⌈log₂ n⌉
for n ≥ 1 and use true zero-based positions as words. Let A be
empty. Pick any exceptional set E and let T be its complement.
For λ as in [unreliable anchors](RETIRED_ANCHOR.md), a single Las
Vegas basis algorithm has expected comparison count on each order

    O(n + min_E (λ |E| + Σ_{d<H} c_d(E))).

Here c_d(E) counts components containing at least one nonexception.
For instance one can take λ a sufficiently large constant times
L log₂(2L), where L = (1+log* n) log₂(2+log* n).

Indeed the code above describes the order on T by its positions.
Use this as a proposal of singleton packets, appending the omitted
labels in public order. Its local prediction cost is zero since
each singleton minor is a loop or a coloop. Erasing E restores
the true order on the rest. Apply the cited prediction and repair
theorem with the code masses, combining masses for identical
proposals. This argument uses no oracle for position thresholds.
With E empty one can also sort deterministically by
[weighted insertion](FORECAST_CODE.md#2-use-the-code-without-receiving-it).

The minimum is computable **for analysis given the order**. Link
each component to its unique parent at the previous depth. At a
node with m leaves either discard all for λm or pay one and sum
the child costs. At depth H keeping costs zero. This recurrence
follows because the only way to avoid a node's unit charge is to
discard every leaf below it. It can save the long tails of early
isolates. On an all-loop matroid every label is isolated from the
start and the expression charges n min(H,λ) inside the minimum,
even though the optimum is free. A universal linear bound still
needs a way to avoid requesting unnecessary information.

## Checks

[Lean](../../LinearMatroid/AnchoredForest.lean) proves the path
arguments given the local skipped-edge and projection properties,
bit uniqueness from seeds, the forest cut identity and the unary
budget. [PrefixForest](../../LinearMatroid/PrefixForest.lean) supplies
the earlier simultaneous prefix record. The Kruskal construction
of the masks, code assembly, search and optimisation corollary are
written arguments. The [finite checker](../../scripts/check_anchored_forest.py)
tests both passes and decoding against the full exchange graph.

## Unequal depths and the cost of knowing when to stop

Allow addresses to be leaves of any public ordered binary tree
of height H. Count c_d only in **internal** nodes at depth d. Let
b be the length under any public prefix code for the vector of
requested leaf depths, given T. Anchor depths are known. Then the
same adaptive search costs

    O(n + b + Σ_{d<H} c_d)

provided a comparison can test any cut between leaves. A constant
number of possible depths gives b = O(n), irrespective of H.
Alternatively send the histogram and the rank of the depth vector
among permutations with that histogram, as in
[pruned forecasting](PRUNED_FORECAST.md). For H ≤ n the histogram
itself takes O(n) bits by stars and bars.

Pad leaves with trailing zeroes for the two forest passes. At any
depth d, a live edge cannot join a finished terminal to one still
active. Its endpoints agree for d bits and the leaves are prefix-free.
Thus we can ignore finished components entirely for the seed bits.

Root each tree of D at its anchor when present and otherwise at
the smallest ID. For the edge to a child of depth j, send only
j−min(j,s) ones and a delimiter, plus one parity bit. If s ≥ j,
the endpoints occupy the same leaf, so this truncation loses no
information needed by the decoder. Charge one of the ones, if
present, to the edge. Each remaining one corresponds to a level

    s < d < j.

At that level the child is still active and its parent edge has
been cut. It is the unique vertex closest to the root in its live
component. That component contains no anchor because any anchor
would be the original root. Different charges at that level therefore
use different components counted in c_d. This proves the bound.
Lean's `variableBudget` proves the summation given the per-level
injection bound. The checker tests the injection counts against
the original graph on random prefix-free trees.

**Why pay for depths?** Take the rank-one uniform matroid and n
ordered external gaps, one label per gap in arbitrary order.
Make the last gap a leaf and recurse on all earlier gaps. Every
internal node contains the cheapest label and its slice is connected.
Thus Σ c_d = n−1 for all labels requested and no anchors. Yet
the addresses distinguish n! permutations. Even with the histogram
known the depths themselves encode the permutation up to the order
of the cheapest two labels. This rules out dropping b in general
for address search. Finding the cheapest label alone takes n−1
comparisons.
