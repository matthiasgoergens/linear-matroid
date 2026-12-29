# One forest for every split

[Forecasting the remaining gaps](GAP_FORECAST.md) gives exact
deterministic O(n log₂(2+log₂(n+1)) + h) comparisons for submodular
greedy with answer code length h. A single matroid needs just n answer bits.

[Backwards reconstruction](../pivots/GAP_REPLAY.md) gives a pointwise bound charging dates only for labels removed during the search.

**Update.** [Closing components](SEAL.md) gives a general
O(n (1 + log* n)²) expected comparison bound and a transfer for
excluded direct sums without line bounds.

[One joint forest](../batches/JOINT_FOREST.md) gives O(n log log n + h)
expected comparisons for any batch of unordered bases or submodular
greedy increments with an h-bit description of the joint answer.

**Theorem.** On every finite matroid and every fixed weight order an
always correct algorithm finds a minimum basis in expected
O(n log₂(2 + log₂ n)) weight comparisons. Only the choice of a
sample is random. Break ties by public ID throughout.

This gives an elementary alternative to [the channel argument](CHANNEL_RAMPS.md).
All matroid operations and computation on hypothetical orders are
free here. The solver can enumerate exponentially many objects.

Think of binary searches for the positions of all labels among
sorted anchors. Stop searching each label when its matroid component
becomes small. A single forest describes which labels stay together
at every resolution. Each edge needs just its time of separation.
We can then buy many consecutive answers in one interval search.
Even if we overshoot a stopping point, we pay for that uncertainty
at most once per label.

**Limit.** [The split transcript lower bound](../lower-bounds/CUT_BARRIER.md) shows
the log log factor is necessary for this client even with arbitrary
adaptive cuts. It applies already on nested and outerplanar graphic
matroids with a fixed optimum.

## The client

Take n ≥ 2, L = ⌈log₂(n+1)⌉, k = ⌊n/L⌋, H = ⌈log₂(k+1)⌉.
Sort k distinct anchors. Write R(x) for the number of anchors at
or before x, an H-bit word, most significant bit first. Testing
R(x) ≥ j costs at most one comparison with anchor j (one-based),
including trivial cases outside the range. Testing interval membership
and identifying the side of a miss costs at most two.

Start with the whole matroid. At depth d split the current minor
into connected components using only the matroid. Process them in
order of minimum ID.

* At d = H or component size ≤ H, put the component aside.
* Otherwise request bit d (zero-based) for each member in ID order.
  Recurse at depth d+1 on the restriction to the zero side, then
  on the contraction of the zero side, ignoring empty sides.

Every current set shares its first d bits. The zero side precedes
the one side, so greedy factors through these two minors.
Components are direct summands. After finishing all requests, sort
each set put aside and run greedy in its minor. Their union is the
answer. Postponing sorts keeps requests deterministic given earlier
answers and public information.

## Counting transcripts

Fix even a badly chosen sorted sample. The transcript T is the list
of requested bits, equivalently one stopped prefix per label. We
claim there are at most 2^B choices, where

    B = 5n + n ⌈log₂(H+1)⌉.

Here is a description given the true order. The solver never receives
it. Let G be the greedy basis. Join x in G to y outside G whenever
replacing x by y gives a basis. Every such x precedes y. Use the
increasing potential

    q(x) = n · (the H bits of R(x) read in base four) + position(x),

with positions starting at zero. Take the first minimum spanning forest F for costs q(y)−q(x) in a
fixed public enumeration of edge lists of length at most n.

Send G as a bit vector and degrees in F in unary with delimiters.
This costs at most 4n bits including padding. The decoder takes the
first spanning forest with these degrees in the graph determined
by G. Indeed the cost is the sum of degree times q outside G minus
the corresponding sum inside G. Every forest with those degrees
ties. See [exchange forests](../entropy/CONTACT_FOREST.md).

For every d, all edges internal to a d-bit prefix are cheaper than
all edges between different d-bit prefixes. With t = H−d, the suffix
contributes at most A = n(4^t−1)/3. Internal gaps are at most A+n−1.
Crossing gaps are at least n·4^t−A+1 since the rank term increases.
The strict inequality holds even at t = 0. Thus F restricted to each
prefix spans exactly the components there. Otherwise an internal
edge connecting two forest pieces would have a path in F containing
a costlier crossing edge, contradicting minimality by exchange.

Why do these induced graphs describe the actual minors? At a cut
with earlier part U and later part V, G∩U spans U. On U a swap
preserves its basis exactly when it preserves G, since every basis
of U has the same closure and extends by G∩V. On V this is the
definition of contraction using G∩U. Direct sums simply separate
the graph. The fundamental exchange graph for any basis gives
the matroid components. Indeed its edges lie on fundamental circuits,
and each graph component is spanned by its own basis labels, so the
ranks sum to the full rank. Inductively the client at depth d sees
whole components of the prefix graphs. Different parent components
cannot reconnect under further restriction. Stopping a whole
component early has no effect on its siblings.

For each forest edge send the common prefix length in 0,…,H.
At depth d keep edges of length ≥ d. Within each queried component
send the next bit of the smallest ID. Propagate it along the tree,
flipping exactly on edges of length d. This recovers both sides
and hence all subsequent calls. There are at most n/(H+1) queried
components per depth, so n root bits suffice even when every label in
a component takes the same side. Pad each field to its budget. This proves the claim.

## Turning the count into comparisons

The next argument works for any deterministic client requesting
successive bits of the labels' words. Keep one unit of weight per
distinct feasible transcript. For example, enumerate hypothetical
orders consistent with the sorted anchors, run the client on each,
and deduplicate. Alternatively decode B-bit strings and replay the
client. Keep only exact replays which consume the entire trace
and terminate, and deduplicate. One can test feasibility by asking
whether some hypothetical order with the public anchor order
produces those prefixes.

There is also a convenient relaxation used in
[SplitRun](../../LinearMatroid/SplitRun.lean). Fix the anchor words and
branch freely at every other request until the client stops.
Even words encoding numbers above k are harmless for the count.
Extend the stopped prefixes arbitrarily to H bits and order labels
by those words with public tie breaking. This gives the ordered
input for the forest proof, which only uses monotonicity of words,
even if the words do not equal the actual anchor counts. The true
trace remains among the candidates.
Neither method consults any further actual weights.

Cache a prefix per label, initially empty. Give the client only the
requested bit, dropping transcripts inconsistent with public answers.
If the cache suffices this is free. Otherwise the client has reached
the end of the cached prefix v for x. All surviving transcripts now
prescribe a strictly longer prefix for x extending v.

### Discount a completed path once

At any node u let C(u) be the weight of transcripts requiring x
to **strictly continue** below u. Let W be the current total weight.
Initially C(v) = W. While C(u) > W/2 follow the child containing
greater weight of prescribed endpoints in its subtree, including
the child itself. These two child masses sum to C(u). Break ties
publicly. Stop at q when C(q) ≤ W/2. This happens by the leaf,
and q is a strict descendant of v. Its subtree contains more than
W/4 of the weight by the last step.

Test membership of R(x) in q's interval.

* **Miss.** Drop all candidates requiring x to reach q or below.
  This leaves less than 3W/4. Buy the single requested bit at v
  if necessary and append it to the cache.
* **Hit.** Cache q. Drop incompatible prefixes. Keep the weight of
  candidates strictly continuing below q. **Halve** the weight of
  everyone else who survived, i.e. those stopping at q or one of
  its ancestors. The remaining weight is at most
  C(q) + (W−C(q))/2 ≤ 3W/4.

Return the requested bit and filter as usual. This costs at most
three comparisons per uncached request. The true transcript is never
dropped. Whenever it pays the discount, the cache now covers every
future request for this label. Thus it pays at most n discounts
even under arbitrarily interleaved requests. Charging immediately
matters because several labels could share the same future drop in
candidate count.

More generally give T any positive initial weight w(T) out of total
W₀. After m uncached requests,

    w(T) / 2^n ≤ remaining weight ≤ (3/4)^m W₀.

This proves a **deterministic, per-transcript** comparison bound

    3 (n + log₂(W₀/w(T))) / log₂(4/3).

It is independent of path height. With unit weights the log term
is at most B. With a prior it is the surprise of T, giving an
entropy bound on averaging. Ordinary comparison answers can be
included in T and queried directly at their additional cost.
See [the earlier prior argument](../channels/STOPPED_PATHS.md).

## Paying for the terminal sorts

Choose the anchors uniformly without replacement. Sorting them costs
O(k log₂(k+1)) = O(n). For any fixed x, a label j positions away
has the same R only if the j positions after the earlier label up
to and including the later one avoid the sample. This has probability
at most (1−k/n)^j. Thus the expected size of x's cell is at most
1+2n/k. Its terminal set has size at most H plus its cell size.
Merge sort charges at most ⌈log₂ s⌉ per label in a set of size s
on average. By concavity of log the expected total is at most

    n (1 + log₂(H + 1 + 2n/k)) = O(n log₂(2L)).

No independence between the stopping decision and cell size is used.

## What remains

The split times alone have a budget of n⌈log₂(H+1)⌉ bits.
The simulator now has linear overhead. The terminal sorts also cost
O(n log log n) in expectation. Those can be replaced by recursive
calls, but obtaining a linear bound still requires accounting for
repeated visits. A natural next test is to encode only separations
that matter to a large child and finish several small pieces together.

[Lean](../../LinearMatroid/SplitCode.lean) checks suffix span, gap
separation, bit propagation, hit and miss inequalities, geometric
decay and the final multiplicative budget given survival.
[Degree decoding](../../LinearMatroid/ContactForest.lean) is separate.
The full theorem above is a written proof.
[Decoder tests](../../scripts/check_split_code.py) compare against direct minor
computations. [Discount tests](../../scripts/check_split_discount.py) exercise
the simulator separately with exact rational weights.

## Appendix. An earlier search with height-dependent overhead

The following alternative explains [the bucket tests](../../scripts/check_split_search.py).
Start again with unit weights and the same cache convention.

From v walk to depth H, at each node following the heavier child
among candidates whose prescribed prefix for x **strictly continues**
from this node. Break ties publicly, even when both masses vanish.
Partition extensions of v into the sibling subtrees left behind
(one per possible first deviation) and the final leaf. These ≤ H+1
buckets are intervals when sorted by value.

Distribute each candidate's weight uniformly among the buckets
intersecting its prescribed prefix cylinder. A prescribed prefix
off the path forces one bucket. A stop on the path permits the
remaining buckets from there through the leaf.

Every **deviation** bucket has at most half the total weight W.
Among candidates strictly continuing at its branch at most half
by weight take that deviation. Candidates stopping on the path
at or above that branch contribute at most half their weight each,
since they have at least two choices. All other contributions vanish.
The final leaf may be heavier.

Locate the actual bucket by testing a weighted median bucket, then
recursing on the appropriate side on a miss. Each miss at least
halves the remaining mass. Retain only the shares allocated to the
bucket found, of total weight V. Cache its defining prefix through
the deviation bit inclusive, or the entire word for the leaf.
The true transcript always has positive weight, so zero-mass
intervals can be skipped. Rational arithmetic suffices.

If the true transcript ever splits its weight among multiple buckets,
its prescribed prefix ends on the path at or before the branch
found (or before the final leaf). The cache now answers **every**
remaining request for x. Consequently the true transcript still has
weight at least (H+1)^(-n) at the end. Each such loss is paid only
once per label, regardless of how many times others are queried.

The sum of log₂(W/V) over searches is at most B+n log₂(H+1) by
telescoping, including any free filtering. It bounds both the total
number of median misses and the number of deviation outcomes.
There are at most n final-leaf outcomes. Including the successful
test in each search gives at most

    4(B+n log₂(H+1)) + 2n

comparisons for the whole transcript on **every** input and sample.


## Executable scope

[SplitCorrect](../../LinearMatroid/SplitCorrect.lean) proves
`Runnable.splitDirect_spec` for a lawful rank oracle, a strict
order given by injective natural weights and a duplicate-free
ground list. The executable returns the basis and comparison count
in one traversal. Correctness holds for every duplicate-free sample.
The expected bound below holds with independent anchor sampling.
The caller supplies the sampled labels. The expectation is an
exact finite sum over all sampling outcomes.

The proof follows the winners into each terminal.
[ComponentWins](../../LinearMatroid/ComponentWins.lean) preserves the
greedy test on passing to one component.
[ChildWins](../../LinearMatroid/ChildWins.lean) proves that the zero
side precedes the one side, so each child's greedy test matches
its parent's. [ScanResult](../../LinearMatroid/ScanResult.lean) verifies
the terminal greedy loop. Since the terminals partition the input,
their local answers give exactly the global winners.

The older `splitSolve` wrapper, based on Claude's wild-labels
8f6a6a9, checks the comparison log and can fall back to another
solver. The direct runner bypasses that wrapper entirely.

[ForestCount](../../LinearMatroid/ForestCount.lean) proves the 4n-bit
basis and degree encoding, its decoding under public feasibility
and the tie rule, and the bound of 2^(4n+p) distinct transcripts
given a p-bit payload that completes decoding. Its potentials can
differ across transcripts. It is independent of the executable.

[PrefixForest](../../LinearMatroid/PrefixForest.lean) proves
`MaskSpan.prefixRecord`. Given the publicly determined bipartite
exchange graph, equal-length words nondecreasing in base-four value
along edges, and positions strictly increasing along edges, it
produces a record for the 4n-bit code. At every depth any Boolean
colouring constant along the surviving forest edges is constant
along every surviving graph edge. Taking the colour to indicate
membership in a component gives the connectivity claim.

The proof uses cuts in place of paths. Each selected edge has a
witness cut crossing only that edge, since deleting it would
strictly reduce cost. If a colouring distinguishes the ends of a
graph edge e but agrees across every forest edge no dearer than e,
correct the remaining disagreements one at a time by XOR with
their witness cuts. None of these cuts can separate e, since then
e could replace the more expensive edge. The resulting colouring
is constant on the forest and still separates e, contradicting
spanning. See [MaskSpan](../../LinearMatroid/MaskSpan.lean).
[MaskLength](../../LinearMatroid/MaskLength.lean) bounds the forest size
by splitting at a witness cut. [PublicForest](../../LinearMatroid/PublicForest.lean)
minimises the total gap, then the public list index among minimisers.

[SplitPayload](../../LinearMatroid/SplitPayload.lean) proves
`ForestCount.splitCount` with exponent 5n + nw for H < 2^w.
It packs n split times and n root bits, propagating equality from
the roots over surviving edges. `rootSlots` proves that the number
of requested components fits the root budget given the per-level
size bounds. The bit flip rule is only used for d < H. Equal words have split
time H and no differing bit at H.

[PrefixClasses](../../LinearMatroid/PrefixClasses.lean) constructs the
encoding directly. [EdgeTimes](../../LinearMatroid/EdgeTimes.lean) assigns
the longest common prefix length to each forest edge.
[RootPacking](../../LinearMatroid/RootPacking.lean) chooses at most n
representatives across the H levels using just the recovered
forest and times. At each depth these hit every class of size > H.
Thus even if a path asks for only some of the available bits, every
one it does ask for is determined. This avoids sending component
identifiers or separately proving a public schedule.

[ScriptCount](../../LinearMatroid/ScriptCount.lean) connects that encoding
to actual decision trees. Two paths agreeing at the requests on
the first path must coincide, by induction from the root.
`Runnable.split_play_from_components` bounds twice the cost of the
simulator by 15(5n+nk+|E|)+24 when H < 2^k. Its structural hypothesis
requires one graph per basis and a realisation of each path by words
and positions ordered along the graph edges. Each query must read
its word in a prefix component of size > H.

[ScriptWords](../../LinearMatroid/ScriptWords.lean) proves that every
path can be replayed using complete words. It pads the unasked
suffixes with zeroes and copies the forced bits. This works even
for hypothetical paths that no assignment of actual weights could
produce. [ClientGeometry](../../LinearMatroid/ClientGeometry.lean) proves
`comparison_bound` from a local invariant. Given any full word
assignment, supply an ordered exchange graph and an invariant of
the current contracted list, live list and depth. Initially it
must hold on the entire ground set. In each large component it
must certify that the queried elements lie in prefix classes of
size > H and pass to both child minors. The theorem verifies the
program loops and actual partitions, including forced labels.
[MatroidGeometry](../../LinearMatroid/MatroidGeometry.lean) proves the
invariant for every lawful rank. The current ground list has no
duplicates and shares a prefix. It has a basis all of whose exchanges
are global exchanges. [ComponentMinor](../../LinearMatroid/ComponentMinor.lean)
restricts this invariant to one component. Inside that component,
[WordOrder](../../LinearMatroid/WordOrder.lean) makes the zero side tight,
so both child exchange graphs inherit the same property.

[OrderedBasis](../../LinearMatroid/OrderedBasis.lean) initialises the proof
by greedy in base-four order. [IndexedGraph](../../LinearMatroid/IndexedGraph.lean)
recovers the global graph using only the public ground list and
basis bits. The potential can use offset zero on winners and one
on losers in place of position. Only strict increase on exchange
edges matters. For n < 2 use offset zero throughout.

Thus `scripts_lawful` proves the script bound for the actual tree,
including hypothetical paths. For n distinct labels, sorted anchors
and any forced-bit function, `split_play_lawful` proves

    2 × comparisons in the request loop ≤ 15(6+k)n + 24,  H < 2^k.

The k in this display counts bits per edge time, not anchors.

[ComponentFold](../../LinearMatroid/ComponentFold.lean) and
[ExchangeCuts](../../LinearMatroid/ExchangeCuts.lean) connect the actual
`Runnable.components` to the proof. Its output flattens to a
permutation of the live labels. For every Boolean cut and every
basis of the current minor, the cut is constant on each output
group iff no fundamental exchange crosses it. In particular the
client can use an arbitrary public basis while the encoder uses
the hidden greedy one. The proof uses only `Runnable.Lawful`.

[InducedExchange](../../LinearMatroid/InducedExchange.lean) verifies the
minor step from a tight cut. The two parts of the parent basis
are bases in the restriction and contraction, respectively.
`lowEdges` and `highEdges` identify the two child exchange graphs
exactly with the induced subgraphs. The `tight` theorem above
supplies tightness when the cut respects all exchange directions.

[Discount](../../LinearMatroid/Discount.lean), contributed by Claude on
wild-labels at 99df32b, proves the abstract simulator bound.
With the continuation condition, a true candidate, and at most
2^B candidates, m uncached requests satisfy 2 floor(m/5) ≤ B+n.
The correspondence to the executable simulator remains separate.


[ClientTree](../../LinearMatroid/ClientTree.lean) proves uniqueness of
the answer strings, presence of the path selected by the actual
words, and strict continuation beyond the publicly read bits for
every candidate matching the answer prefix. True-word prefix
correctness assumes the client requests successive bit indices.
[TraceWords](../../LinearMatroid/TraceWords.lean) verifies the per-label
word accumulator. The executable uses the discount machine directly
as in Claude's 38308b8. The cache and live weight invariants are
needed to apply the continuation result to the machine. Run
`lake env lean SplitDemo.lean` for the small binary examples.

[ClientIndex](../../LinearMatroid/ClientIndex.lean) discharges the
successive-index premise for the actual `clientM` tree on any
duplicate-free ground list. It proves all candidates have short
words, the true candidate has the required prefixes, and a cache
miss satisfies strict continuation provided the cache covers the
public bits and positive-weight candidates agree with them.
`ClientIndex.budget` specialises the discount bound assuming a
count bound and a run of the abstract machine. Claude's
[interval](../../LinearMatroid/SplitInterval.lean) and
[sort](../../LinearMatroid/SplitSort.lean) proofs establish the binary
interval identity and merge sort's order, permutation and cost.

[ClientBudget](../../LinearMatroid/ClientBudget.lean) now proves
`play_budget` for the whole request loop, conditional on the
number of scripts being ≤ 2^B and the local `Answers` interface.
Twice the number of comparisons is at most 15(B+n)+24. It proves
the cache and positive-weight invariants along execution and derives
strict continuation at every miss.

[SplitAnchors](../../LinearMatroid/SplitAnchors.lean) and
[SplitBound](../../LinearMatroid/SplitBound.lean) now discharge that
interface for the executable simulator. Claude's
`Runnable.split_play_sorted` assumes sorted anchors, a comparator
implementing strict weight order, a duplicate-free ground list
and at most 2^B scripts. It bounds the cost of playing the actual
client tree, including cache misses and public filtering. The
script count is discharged above. The complete cost calculation follows below.

[PlayValue](../../LinearMatroid/PlayValue.lean) transfers postconditions
proved on the true word path to the result of the comparison loop.
It also proves compatibility of forced anchor bits for strictly
sorted anchors. [TerminalPartition](../../LinearMatroid/TerminalPartition.lean)
proves that the returned terminal sets partition the input. Every
terminal of size greater than H has just one anchor rank.

[TerminalCost](../../LinearMatroid/TerminalCost.lean) now gives a
deterministic alternative to the concavity step. Let D count
ordered pairs with the same anchor rank, including the diagonal.
For every integer j with H ≤ 2^j the sum T of the actual merge
sort comparison counts on the returned terminals satisfies

    2^j T ≤ 2^j j n + D.

Small terminals cost at most j per item. For a large terminal of
size s, use j + floor(s / 2^j) merge levels. Each of its s items
has at least s partners in its bucket, paying for the extra levels.
The sampling estimate above gives E[D] ≤ n(1+2n/k), so choosing
2^j between L and 2L gives E[T] ≤ jn + O(n). The Lean proof below uses independent
sampling for the expectation step.

## Full comparison count in Lean

[SplitTotal](../../LinearMatroid/SplitTotal.lean) proves the exact cost
decomposition for `splitProg`, including both nested final loops.
[SplitExpectation](../../LinearMatroid/SplitExpectation.lean) proves
`Runnable.split_expected` for every fixed injective weight function,
comparison oracle implementing its order, lawful rank and
duplicate-free ground list. Put j = heightOf(heightOf(n)), where
heightOf(n) is the least h with n < 2^h. Independently mark each
label with probability 1/D, D = 2^j. The expected comparison count is

    at most (108 + 16j)n + 12.

This uses independent sampling in place of the fixed-size sample
in the first proof. [SampleMass](../../LinearMatroid/SampleMass.lean)
counts one way to include each label and D−1 ways to skip it.
The theorem multiplies both sides by the number D^n of equally
likely outcomes. At n = 0 the same statement uses D = 1.

[ExpectedCollisions](../../LinearMatroid/ExpectedCollisions.lean) analyses
the sum in increasing weight order. Permutation invariance lets us
do this without sorting the ground set in the algorithm. The number
of unmarked labels before the first mark has expectation at most
D−1 by induction. Prepending a new minimum to a suffix contributes
its diagonal pair and two ordered pairs for each member of this
initial interval. Whether the minimum itself is marked makes no
difference to equality of anchor ranks. Hence the expected number
of collisions is at most (2D−1)n. This pays for the terminal sorts.
The initial sort costs at most D comparisons per anchor and hence
at most n in expectation.

The theorem counts the comparison program directly. It does not
charge the optional `certifiedLog` wrapper used by `splitSolve`.
