# Reuse the transcript to recover the hidden blocks

**[Counting future splits](FUTURE_TREES.md)** gives deterministic
prediction and exact expected O(n H log₂(2H)) comparisons on every
matroid, H = 1 + log* n. A single pass prices each split by how
many continuation trees it leaves. Lean verifies the core accounting.
The complete algorithm has a written proof.

[Reusing degrees](LOAD_REPLAY.md) allows the graphs and the underlying matchings to change across public splits.

[Recovering trigger order](PORTAL_FLOOD.md) improves the bound at
packing depth h to O(n H log₂²(2H)) for H = 1+h. Prediction is
deterministic. Exact optimisation uses randomised repair.

[Stopping early](../adaptive-tests/ROUTE_TOLL.md) gives n · 2^O(√log₂(2H)) expected
comparisons for sparse matching and linkage networks, H = 1 + log* n.
This permits exponential growth and unbounded degrees.

**Theorem (written proof).** For H = 1 + log* n, every n-element
matroid admits exact minimum basis optimisation in expected

    O(n H log₂²(2H))

weight comparisons on every order. We use public tie breaks and
free unweighted work. This improves the [degree dichotomy](DENSE_SEAL.md)
and bypasses the exponential cost of nominations. There is still
a superlinear factor. No efficient running time is claimed.

[Witness paths](../prices/WITNESS_CLOCK.md) save one logarithmic factor on
matroids excluding the cycle matroid of any fixed fan as a minor.
No representability assumption is needed.

[One-pass decoding](ERASE_FLOOD.md) saves a factor log₂(2H)
under a bound on dependence between anchor replies. The decoder
can reconstruct the very replies where its forecasts failed.
Whether this helps on every input remains open.

[Interval decoding](AMBIGUOUS_FLOOD.md) saves a factor of order
log₂ log₂(2H) when closed nontrigger outsiders see few different
earlier blocks. A binary example shows why repeated encounters
can cost more than one bit per outsider.

The difficulty in [sharing price descriptions](../prices/SHARED_PRICES.md)
was that we might need an entire new forest at every split, even
given the true basis. Here we use **several passes at the same
split**. Whenever a probe succeeds, its comparison helps the next
decoder find its way through the block. Only failed probes and
sampling exceptions need a separate message. That message becomes
cheaper as we proceed.

## 1. The hidden plan

Use [closing components](SEAL.md#1-describe-the-hidden-partition)
in a call on m labels, above a large absolute cutoff. Set
L = ⌈log₂ m⌉ and a = L³. In the analysis only, take the true basis
G and its exchange graph with edges from winners x to outsiders y.
Every edge has x cheaper than y. Start with the winners, insert
outsiders in increasing order with their edges to remaining winners,
and close and remove the newly formed component whenever its size
exceeds a. Call the last outsider its trigger. Number closed blocks
in this order. Give terminal components one common final number.

Each closed block is connected, and removing its trigger leaves
components of size at most a. The terminal components have size at
most a already. These statements hold for the ordinary projected
matroids by the induced exchange graph identity in SEAL. Every edge
is internal or goes to a strictly later block. For a crossing from
block i the trigger of i is strictly between the endpoints. Every
member of i is at or before its trigger, since each winner there
has an internal neighbour. These properties need no guesses about
the ordering of terminals.

Draw a fresh independent sample of labels at rate 1/L. Sort it as
a chain of anchors once, in expected O(m) comparisons. Fix the
hidden plan before this draw. For each closed block i let tᵢ be the
number of anchors at or before its trigger. All passes use this
same sample, plan and header (the ordered triggers and their tᵢ).

A geometric exception is a closed vertex after the last such anchor
in its block's prefix. If there is no such anchor, count every
vertex in the block. The exceptional vertices at i lie in the trailing
run of unsampled labels ending with the trigger, of expected length
at most Σ_{j≥1}(1−1/L)^j ≤ L. This also covers an empty sample.
There are at most m/(a+1) blocks that close. The expected total
exception count is at most m/L².

## 2. One forecast per label

For the true record in each pass, forecast these positions on the
anchor chain, indexed from one. Zero is a blank.

* A closed winner in i asks for tᵢ. A terminal winner asks for zero.
* An outsider asks for the maximum tᵢ on its crossing in-neighbours,
  or zero if there are none.

A forecast is resolved if its comparison is known by transitivity
or directly. An anchor target already knows every such answer,
including equality. We use the [weighted row search](../prices/CHAIN_PROBE.md)
to try to resolve these forecasts without being told them.

Consider the transcript after a pass. The **stamp** of an outsider
y is the last anchor position certified strictly cheaper than y, or
zero if none. It can be computed from the transcript for any label.
Call y bad if its forecast is unresolved or y is a geometric
exception. Then on every edge x → y from a closed block i, for
a good outsider y,

    y in block i    iff    stamp(y) < tᵢ.

Indeed an internal good outsider is no dearer than anchor tᵢ.
An external outsider has a forecast at least tᵢ, and that anchor,
when positive, is strictly cheaper than the outsider. The zero case
is automatic. The decoder needs neither the correct anchor ranks
in the whole order nor the actual weight of a trigger.

On the final pass, every crossing with both forecasts resolved and
a nonexceptional winner is certified by the comparisons. The winner
is at or before its positive anchor, and the outsider is strictly
after an anchor at least that far along the same chain.

## 3. Decode a block starting at its trigger

Give the decoder G, the header, the previous transcript and a
message about bad outsiders. Before the first pass declare every
outsider bad. We explain the message and prove exact reconstruction.
This is a hypothetical record in the probe algorithm. The comparison
algorithm never receives the true record.

Root an arbitrary spanning tree of each closed block at its trigger.
For each **bad nonroot outsider in a closed block**, record just the
tree edge from its parent winner to it. Send

1. the bad outsider mask,
2. the mask of outsiders receiving such an edge,
3. the number of these edges sent by each winner.

Let the decoder form the union of **all** edge sets in the fundamental
graph with these endpoint degrees. Every edge in the union stays in
one block. At any block prefix the sum of winner degrees minus the
sum of outsider degrees is zero in the true message. Internal edges
cancel and crossings can only point out, so the same degrees forbid
every crossing. The union contains all the true recorded tree edges.
This is the [degree argument](SEAL.md#2-send-the-partition-in-linear-bits-without-its-order)
without needing the decoder to choose the right tree.

Process triggers in header order. For block i start at its trigger.
Traverse these arcs to exhaustion on the remaining vertices.

* From an outsider, visit all remaining adjacent winners.
* From a winner, visit every adjacent good outsider with stamp below
  tᵢ. Also follow every edge of the decoded union to its outsider.

No step leaves i. A winner adjacent to a reached outsider can only
be in this or an earlier block, and earlier blocks have gone. The
other direction uses the stamp test and degree argument. Every
rooted tree path is traversable, since a forward step into a bad
outsider has its parent edge recorded. Thus exactly i is recovered.
Remove it and continue. The remainder is terminal. We can now give
the exact forecasts of Section 2, including the crossing test at
outsiders. Malformed messages can always produce blank forecasts.

## 4. Algorithm and charges

At the start of a prediction on n labels put

    c = ⌈log₂(16H)⌉,     b = 65536c,     K = c+12,     p = 2^(−c).

Use K passes per nonterminal call. Each pass has **its own**
population of records, initially uniform on all n-bit masks.
Keep each population across the whole traversal, processing
siblings sequentially. Pass i at a call uses the transcript through
pass i−1 there, irrespective of which populations produced it.
All populations see the same chosen child problems.

At each pass branch the current population into forecasts by the
decoder above. For the header use fixed length: a count and two
integers per trigger in L+1 bits each, padding up to ⌊m/(a+1)⌋
triggers. This takes at most 8m/L² bits above the cutoff. For each
of the two masks independently use probability p per one. Encode
each winner count j with mass (1−p)p^j (use all m coordinates).
One can truncate at m and give unused mass to blanks. All choices
use dyadic weights. If u outsiders are bad, the message after the
header costs at most

    3cu + 6pm bits

in negative binary log mass. There are at most u recorded edges,
and −log₂(1−p) ≤ 2p. This same rule works in pass one with u ≤ m.

Run b+c weighted median probes per label for this population.
Sort records by forecast position. Each comparison resolves at
least half the remaining mass, counting comparisons resolved by
the sorted chain, and blanks need no probe. Add 2^b extra copies
of each surviving record, preserving all original copies. Thus
mass grows by at most a factor 1+p per label. A record whose forecast
is still unresolved gains a factor at least 2^b. See the
[row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) for the comparison tree.

Only after all K passes choose a candidate basis and split by the
[minimum crossing cover search](SEAL.md#4-choose-a-partition-we-can-actually-use),
using bound a and the accumulated comparisons. Skip its triggers
and recurse on the projected components. Sort at the cutoff. Just
as in [shared prices](../prices/SHARED_PRICES.md#3-why-patching-the-records-pays-for-itself),
at every descent branch each population independently on changing
each surviving mask bit with probability p. A record retains the
masks of pending siblings. The evolution can use exhaustive finite
search. No structural choices require additional comparisons.

## 5. Why the bad sets shrink

Analyse a realised traversal. Let V be total nonterminal size. Take
the cutoff sufficiently large that two iterations of m ↦ ⌈log₂ m⌉³
reduce size to at most log₂ m and successive L values at least halve
along nonterminal paths. Then

    V ≤ 4Hn,       Σ m/L² ≤ n/2048,       pV ≤ n/4.

The second bound follows by summing geometrically on each label's
path and increasing the cutoff. Let T count geometric exceptions
plus skipped candidate triggers over all calls. Conditional expectation
at entry and the candidate trigger cap give E T ≤ n/1024.
We count the same sampling failures **once** in T, though the
decoder can pay for them in every pass.

Let Rᵢ count unresolved true forecast rows in pass i over all calls,
and put R₀ = V. The bad counts for pass i sum to at most Rᵢ₋₁+T.
Let J count the changed bits needed to track the true local optima
on descent. By Section 2 the hidden plan needs a crossing cover
of size at most its final unresolved count plus geometric exceptions.
The chosen cover is at most as large. By the [improving cut bound](../exchanges/IMPROVING_CUTS.md)
and skipping the triggers, that cover plus the skips bounds the
misses of the union of true child bases at the current call.
The union has the original rank, so at most twice as many bits
change, even before restriction to surviving labels. Hence

    J ≤ 2(R_K + T),        final prediction misses ≤ R_K + T.

For each i track the record giving the actual local bases and the
correct decoder messages throughout population i. Its initial mask
costs n bits. The headers cost at most 8Σ m/L², unchanged mask bits
cost at most 2pV, and population growth costs at most 2pV. The
messages cost at most 3c(Rᵢ₋₁+T)+6pV. The growth reward for this
record cannot exceed the entire final mass. Thus, dividing by c,

    65536 Rᵢ ≤ 16n + J + 3T + 3Rᵢ₋₁.

All these inequalities hold on the **same traversal**, even though
later comparisons determined which calls were made. No conditioning
on the final plan is used to estimate the sampling failures.

Put D = 16n+J+3T. Iteration gives 32768 R_K ≤ D + 32768 V/2^K.
As 16384 V ≤ 2^K n, absorbing J yields

    32766 R_K ≤ 18n + 5T.

Consequently expected misses are below n/96. The geometric additive
term and the constant 16n are why the proof only needs logarithmically
many passes in H.

## 6. Exact answer and scope

There are O(log₂(2H)) passes at O(log₂(2H)) comparisons per label
per pass, plus expected linear cost per call for sorting the sample.
Leaves are disjoint and bounded. Apply [prediction repair](../repair/PREDICT.md)
with fresh predictions to obtain the stated exact bound. Its expected
sum of child sizes is at most 31/32 of the parent size, so the
comparison bill is a geometric sum.

[Flood.lean](../../LinearMatroid/Flood.lean) proves safety and coverage of
the union of compatible degree lists, exact block recovery given the
stamp and tree hypotheses, the pass recurrence and the final error
arithmetic. The code lengths, probability analysis, and composition
of the comparison algorithms remain written proofs.

[The decoder test](../../scripts/check_flood.py) generated 12,000 ordered bipartite
graphs, computed their hidden closed blocks and compared them with
the traversal on simulated stamps. All agreed, including 762 empty
samples, 1,553 cases with coincident trigger positions and 160 cases
where the edge union was strictly larger than the recorded tree
edges. This tests the decoder independently of the cost bound.
