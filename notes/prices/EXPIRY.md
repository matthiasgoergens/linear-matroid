# Close a component at its first deadline

[Two forecasts per group](BRACKET_LISTS.md) combine the common slot with a causal search to handle exponential rank lists.

Suppose each label has a bracket on a sorted chain. Can we split
the matroid into ordinary minors so that **all brackets in each
minor have a common slot**? [Distance alone](INTERLEAVED_CUTS.md)
could leave almost half the labels in the way.

**Yes, for prediction, in deterministic linear comparisons.** We
use the exchange graph at an unknown basis. The comparisons tell
us enough to pick a partition and a reference basis. We never have
to identify the graph used in the proof.

## The reduction

Use strict priorities and count weight comparisons only. A certified
chain can be external, part of the ground set, or a mix. Write p(x)
for the number of chain labels at or before x. A predicate p(x) ≥ j
costs at most one comparison. Suppose we know integer brackets

    l(x) ≤ p(x) ≤ u(x).

For n labels and 0 < ε ≤ 1, use O(n/ε) deterministic comparisons
to produce a basis B and a partition into blocks indexed by slots.
Every label of block t has t in its bracket. Put Cₜ equal to all
labels assigned strictly earlier slots. The block problem is

    restrict M/Cₜ to block t.

The union of its local minimum bases is a basis and misses at most
εn global winners. These local solves are extra. Nothing requires
their answers when choosing the partition. Structural computation,
including enumeration of bases, is free.

More precisely **every** true graph in a menu of at most 2^C
directed graphs can be treated simultaneously in O((n+C)/ε)
comparisons. True here means arrows respect the actual strict order.
For each such graph there is an assignment of dates d inside the
brackets with all arrows going weakly forward in date. Outside a set
of at most εn vertices every arrow between different dates is
certified in the correct direction. The assignment and exceptional
set can depend on the graph. Take C = n for the matroid application.

## The hidden sweep

First pretend to see the slots and graph. Repeat until empty.

1. Pick a remaining label z minimising u(z). Set t = u(z).
2. Among the remaining labels with p ≤ t, take the undirected
   connected component containing z. Assign it date t and remove it.

The dates are nondecreasing. Every label x removed has
l(x) ≤ p(x) ≤ t ≤ u(x). Every component contains a label attaining
its date as upper bound, even when many labels share a slot.

For an arrow x → y we have p(x) ≤ p(y). If y were removed first
without x, then x was available and connected to y, impossible.
If x goes first without y, then y was unavailable. Thus

    d(x) = d(y)    or    p(x) ≤ d(x) < p(y) ≤ d(y).

In particular no crossing needs to be separated inside one slot.
This inequality is where the direction of an exchange matters.

## Encode all dates without naming a slot

Take a spanning tree of each removed component, keeping original
edge directions. Send the in- and outdegrees at every vertex in
unary. Each list sums to at most n, so 4n bits suffice with padding.
Even a chain with far more than n slots causes no logarithmic charge.

Here is a decoder that need not recognise the actual trees. Search
for any dates in the brackets and any set of graph edges with the
given degrees satisfying three tests.

* All graph edges go weakly forward in date.
* All chosen edges have equal dates at their ends.
* From each vertex there is an undirected path of chosen edges
  to a vertex whose upper bound equals the starting date.

Two solutions d and f coincide. Sum d(y)−d(x) over the edges
chosen for f. This sum depends only on the degrees and is zero
on the edges chosen for d. Each summand is nonnegative, so d is
constant along every f path. Follow one from x to its endpoint z
in the last test. Then d(x) = d(z) ≤ u(z) = f(x). Interchange
the solutions. This is a pinned version of the [forest argument](../general/SEAL.md).
In particular the decoder does not need any actual p values.

## Find an observable split

Use a record for every graph and degree message. At each label x
forecast the test p(x) ≥ d(x)+1. At each y also forecast

    p(y) ≥ max { d(x)+1 : x → y and d(x) < d(y) },

using zero for an empty set. Impossible thresholds are free.
On a true sweep the first answer is no and the second is yes
at every label. A crossing x → y is therefore certified whenever
the first test at x and the second at y are resolved.

Apply the [row lemma](CHAIN_PROBE.md#the-row-lemma) to the 2n rows
with b = ceil((6n+C)/(εn)) probes each for positive n. Every
record leaves at most εn tests unresolved. This is one run, even
when the two rows of a label have different forecasts. Count
endpoints with any unresolved test in the exceptional set.

For matroids minimise the size of a vertex cover of uncertified
crossings over bases B and date assignments in the brackets with
every fundamental exchange going weakly forward. Count backwards
comparisons as uncertified. The true optimum and sweep supply a
witness with cover size at most εn. Search uses only the transcript.
The selected dates need not bound the actual slots from above.

Every prefix of date blocks is tight at B. Each nonbasis element
in it is spanned by its fundamental support, which lies in that
prefix. Thus the block restriction after contracting Cₜ equals
the ordinary projection fixing B outside the block. Indeed contract
the basis of the prefix instead, then later basis elements stay
independent over the entire prefix through this block. This also
proves that local bases glue to a basis, by extending each prefix
basis. The [improving cut theorem](../exchanges/IMPROVING_CUTS.md) bounds the
missed winners by the cover size.

## Exact consequences and limits

Let D be the maximum number of brackets covering a slot. For
D ≥ 1 and H(D) = 1 + log* D, exact optimisation costs expected

    O(n H(D) log₂²(2H(D)))

additional comparisons. Apply the reduction with ε = 1/96 and
solve the disjoint blocks by [FLOOD](../general/FLOOD.md) at size at most D.
Use [fresh prediction repair](../repair/PREDICT.md) for exactness. Every
recursive minor inherits the same chain, even if a pivot was
deleted. For a reversed order take slots q−p, q the chain length,
using the reflected comparisons with the original equality convention.
Reflect the brackets too. Thus D never increases, and the expected
total size charged is at most 32n. With only a known partial order
one can also use a certified chain from it at no cost.

There is a structural version. At slot t contract all labels with
u < t and restrict to labels whose bracket contains t. Each block
problem is a minor of this active matroid. All forced predecessors
are in Cₜ and the rest of Cₜ is active. So one prediction can use
any solver for minors of the active matroids. For exact repair the
same hypothesis must hold on the recursive instances too. The
overlap bound has this stability automatically.

We may even offer a menu of 2^a bracket systems on the same chain.
Include the system index in the records, paying O(a/ε) additional
comparisons. It suffices that **one** system contains the actual
slots. Search over the offered systems, using only public tests,
including any desired bound on overlap that the witness meets.
A selected system need not be true. The improving cut argument
still applies. For a single prediction this can be useful even
when learning the correct system is expensive.

What remains for arbitrary matroids is to obtain useful active
problems cheaply. Giving every label the entire slot range meets
all hypotheses but permits one block of size n. This result does
not improve the unrestricted worst-case rate.

## Verification

[Expiry.lean](../../LinearMatroid/Expiry.lean) proves the sweep by
well-founded induction, extracts a forest of at most n edges,
and proves the comparison between two admissible date assignments.
Apply it in both directions for uniqueness. The counting, comparison
search composition, minor application and repair bound above are
written proofs. The sweep theorem permits equal slots and directed
cycles.

Run `python3 -B scripts/check_expiry.py`. The exhaustive test checks
18,400 small directed instances including loops of reachability
through tied slots. On 240 binary and Vámos trials the checker
enumerates public plans, probes chain thresholds, minimises the
cover, and checks both descriptions of the block solves against
greedy. The zero-probe control deliberately permits mistakes.
