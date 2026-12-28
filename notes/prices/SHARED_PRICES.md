# Pay for the optimal basis once across adaptive splits

**[Counting future splits](../general/FUTURE_TREES.md)** gives deterministic
prediction and exact expected O(n H log₂(2H)) comparisons on every
matroid, H = 1 + log* n. A single pass prices each split by how
many continuation trees it leaves. Lean verifies the core accounting.
The complete algorithm has a written proof.

[Reusing degrees](../general/LOAD_REPLAY.md) allows the graphs and the underlying matchings to change across public splits.

**[Recover hidden blocks from earlier probes](../general/FLOOD.md).** On
arbitrary matroids the expected comparison bound is now
O(n H log₂²(2H)), H = 1 + log* n. Each successful probe helps
decode the next pass. Only exceptions need extra edges in the
message. This is a written proof with partial Lean verification.

**[Nominate or describe a smaller forest](../general/DENSE_SEAL.md).** For
H = 1 + log* n the general expected comparison bound improves to
O(n H² log₂(2 + log₂ H) / log₂(2H)). The written proof uses
nominations when many vertices have low internal degree and a
compressed description of connected dominating sets otherwise.
Lean verification is partial.

In [closing components](../general/SEAL.md) the algorithm chooses a split that
can disagree with the hidden split, even on the reference basis.
Consequently the next calls have new optimal bases. Do we have to pay
a fresh bit per label to describe them at each level?

**No.** The differences can be charged to the mistakes already paid
for by the price search. A sparse random chain also avoids paying
for a fresh insertion tree. This leaves a separate cost for describing
the price assignment **given** the basis.

## Result

Write H = 1 + log* n and L(m) = ⌈log₂ m⌉. Consider the following
parameter on all minors of an n-label matroid (and their duals).
At size m above a sufficiently large absolute cutoff use the closing
rule of [SEAL §1](../general/SEAL.md#1-describe-the-hidden-partition) with
a = L(m)³. Number the closed blocks by closing order.

Given the actual greedy basis, let a public binary prefix code specify
just **each winner's closed block number**, or a terminal symbol.
Outsider assignments are unnecessary.

One may use any code fixed for that matroid and basis before seeing
weights. The more flexible version below also suffices. The codebook is public. The message identifying the
actual assignment is hidden. Define D as an upper bound on the sum of these
code lengths along the prediction recursion, divided by its initial
size. Require the bound starting from any minor or reversed dual,
for every order and every sequence of valid candidate choices.
Equivalently, to get a computable bound one can maximise by finite
search on the trees described below. A convenient sufficient bound
charges each label its share of its node's worst code length and
sums along a path.

**Theorem (written proof).** Exact optimisation on every order costs

    O(n H (log₂(2H) + D))

expected weight comparisons. In particular a code of O(m/L(m))
bits given the basis at each call gives O(n H log₂(2H)). The usual
forest code gives D = O(H), recovering O(n H²). This is a conditional
improvement. We have no proof of a sublinear code for arbitrary
matroids. The extra logarithm here is the logarithm of H.

## 1. Sparse anchors

At each nonterminal call on m labels sample each label independently
with probability 1/L, L = L(m), and sort the sample. This takes
expected O(m) comparisons. Use fresh randomness. Number sample
positions from one, with zero a bottom sentinel.

Fix the hidden closing plan **before** the draw. In addition to its
code send the sample position at or immediately below each trigger,
meaning the number of sample labels no dearer than that trigger.
There are at most m/(a+1) triggers. Even naming the number of
triggers and each position in full costs O(m/L²) bits.

Forecast one comparison per winner, against the sample position
of its block. For each outsider forecast **two** positions. Take
the two largest distinct numbers of adjacent winners, including
the common terminal number in the ranking. A terminal number or
missing number produces a blank. Every crossing neighbour lies
strictly earlier than the outsider, and every other neighbour is
in its own block. Thus the largest crossing number, if any, is
one of these two. Use its row in the analysis. Always allocate two
rows per label, padding with blanks, since the roles are hidden.
A comparison to oneself is free. For each crossing b → y the two
positions i,j obey i ≤ j, and the sample at j is cheaper than y if
j is positive. The only geometric failure is that the sample at i
may be absent or cheaper than b. Charge every such b to its trigger.
They all lie in the consecutive unsampled run ending at that trigger.
For a fixed trigger its expected length is at most
Σ_{d≥1}(1−1/L)^d ≤ L, including near the start. Thus the expected
number of exceptions at the call is at most m/L². This argument does
not condition on the candidate plan eventually selected.

If neither row is unresolved and b is not exceptional, the transcript
certifies b ≤ sample[i] ≤ sample[j] < y. In particular the sentinel
cannot occur on such an edge. No sample rank in the full order is
ever guessed.

## 2. A single population of records

Start with total mass one and the uniform distribution on all
membership masks at the root. Each record carries its mask through
the entire adaptive recursion. At a call distribute each record's
mass over the possible price descriptions conditional on that mask,
using the prefix weights, including the sample positions above.
Invalid or unused mass can go to blank forecasts. This is a public
operation. The sample is known. Exhaustive structural work is free.
For an anchor target a self-comparison is treated as a known equality,
or both rows are answered directly from the sample order.

Use integers c ≥ 1 and b ≥ 4c. Run the [row search](CHAIN_PROBE.md)
with **b+c** comparisons per row, but add only **2^b** extra copies
of each surviving record. Weighted medians leave mass at most
2^(−b−c) times the initial mass of that row. A forecast comparison
unresolved by the transcript retains its entire record among the
survivors. Thus the total mass grows by at most 1+2^(−c) per row,
while a record with an unresolved forecast gains a factor at least
2^b. All weights can be dyadic.

Choose a candidate by the tests of [SEAL §4](../general/SEAL.md#4-choose-a-partition-we-can-actually-use),
minimising crossing cover size. These tests refer to the transcript,
not to the masses or hidden data. Skip the candidate triggers and
recurse on the resulting projected components of size at most a.
Sort below the cutoff. Every mask is now restricted to the chosen
child grounds. Before use there, branch independently on flipping
each surviving bit with probability 2^(−c). Do this once per child
label. **Keep all mass updates across siblings**, in any public
traversal order. A record can simply carry the masks of all pending
calls. Nothing here asks whether it was correct at earlier nodes.

## 3. Why patching the records pays for itself

Analyse a realised prediction tree. Follow the record that has the
true local basis at every visited node and the true forecasts.
Let R count its unresolved rows, T the sum of geometric exceptions
and skipped candidate triggers, V the total nonterminal call size,
and J the number of bit flips needed on descent.

At a call the true plan needs a cover no larger than its unresolved
rows plus its geometric exceptions. Therefore so does the chosen
plan. The [improving cut lemma](../exchanges/IMPROVING_CUTS.md) and deleting the
triggers show that the union of the **true optima on the chosen
children** misses at most the cover size plus the skipped triggers
from the current optimum. It has the same cardinality. Its symmetric
difference therefore has at most twice that size, even before
restricting to the children's grounds. Summing gives

    J ≤ 2(R+T),        final missed winners ≤ R+T.

This step would fail if the price search charged only the final
prediction error. It charges a cover before any children are solved.

The tracked record starts at mass 2^(−n). Its forecasts cost at most
Dn + O(Σ m/L²) bits. The flip probabilities cost cJ bits for changes
and O(2^(−c)V) for unchanged labels. Comparing its final mass to
the total, using log₂(1+u) ≤ 2u for u ≥ 0, gives

    bR ≤ (1+D)n + O(Σ m/L² + 2^(−c)V) + cJ.

Even though the chosen calls depend on all the comparisons, the
record need only exist in hindsight. Since b ≥ 4c we may absorb
the change term, bounding misses by

    2T + (2/b) ((1+D)n + O(Σ m/L² + 2^(−c)V)).

## 4. Finish

For sufficiently large m two iterations of L(m)³ reduce size to
at most log₂ m. Hence V = O(nH). Also L at least halves down any
path above the cutoff. Thus Σ m/L² is an arbitrarily small constant
times n by increasing the cutoff. By conditional expectation the
same holds for E T, including the m/(a+1) skipped triggers per call.
These estimates apply even if some children disappear entirely.

Choose c = ⌈log₂(2H)⌉ and b a sufficiently large constant times
c+1+D, rounded up. The expected misses are at most n/96. Probing,
sorting samples and solving bounded leaves cost O(nbH) in expectation.
[Prediction repair](../repair/PREDICT.md) gives the claimed exact algorithm.
The same H and D bounds cover its minor calls.

## 5. A way to avoid the forest

Suppose one can name O(m/L²) landmark labels and their block numbers
such that every **closed winner** has an internal outsider among
the landmarks. Take only outsider landmarks in closed blocks.
The earliest neighbouring landmark identifies a closed winner's
block, since all arcs go forward. A terminal winner has no such
neighbour. This recovers the entire required message. No outsider
needs an internal landmark, even if it has many earlier neighbours.

These lists cost O(m/L) bits, giving D = O(1) by the same geometric
sum. For instance if every closed winner has internal degree at least
L³, sampling closed outsiders at rate 1/L² and adding an internal
neighbour for each uncovered closed winner has expected size
O(m/L²), since each miss probability is at most exp(−L).
Alternatively a single outsider may cover a star of arbitrarily many
degree-one winners. The condition is sufficient only.

## 6. Coarsening prices freely

In fact use **any** valid split meeting the size and direction tests
in SEAL §4. Give each winner an index into a common increasing list
of at most m/(a+1) price gaps, or a final dummy index. The gaps
need not come from triggers. For each outsider with crossing edges
require some index among its two largest distinct neighbouring
indices that dominates all crossing neighbour indices and whose
gap is strictly before the outsider. Require each crossing winner
to precede or end at its own gap. That is enough. Use the sample
positions at the gaps in place of trigger positions. The unsampled
runs ending at the gaps have exactly the same expectation bound.
The message need only describe the winner indices given the basis.
Even the identity of the split may stay hidden.

## 7. Why encoding the exact closing rule can still cost linear bits

There is a graphic example even for a **fixed** true basis. Take a
star as the basis, with spokes u,v and N further spokes bᵢ.
An outsider joining
two leaf ends sees exactly the two corresponding spokes. In each
gadget put an outsider xᵢ on u,bᵢ and yᵢ on v,bᵢ. Add a private
spokes for u, each
with its own outsider to u. All spokes are cheaper than all outsiders.

For arbitrarily large m use N = ⌊L(m)³/4⌋ and fit as many
whole gadgets of size 2+3N+2a as possible, padding
with loops. Process gadgets in public order. In each choose any
subset S of the N indices. Insert just the xᵢ with i in S, then
the private outsiders until the u component closes. Its size was
initially 1+2|S| ≤ a, and the private supply suffices. Now process
all remaining outsiders of this gadget. Exactly the bᵢ in S are in
the block of u. Thus the actual winner block numbers distinguish
2^Ω(m) messages at fixed basis. The code for those exact numbers
cannot be uniformly sublinear.

This is a limitation of the encoding, even on easy inputs. On the
displayed orders **one** price between all spokes and all outsiders
already certifies every crossing. Allowing different ways to cover
the crossing inequalities is essential.

## Formal scope

[SharedPrices.lean](../../LinearMatroid/SharedPrices.lean) checks the
position and landmark inequalities, the reduced reward calculation
and the absorption of the bit changes. The row tree is proved in
[ChainProbe.lean](../../LinearMatroid/ChainProbe.lean). The adaptive
population, sparse sampling and full recurrence are written proofs.
