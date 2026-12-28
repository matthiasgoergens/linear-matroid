# Even approximate prediction can require a long chain of deductions

Can we use one [comparison closure](../batches/CLOSURE_SPAN.md) of linear
height to approximate a minimum basis? For ordinary selection a
sparse graph suffices, even though the [exact rank barrier](../lower-bounds/SPAN_BARRIER.md)
is quadratic. For arbitrary matroids the answer is **no**, already
on binary matroids supplied as two bases.

For rules local to a single endpoint we get a stronger conclusion.
[Computing any simultaneous certificate](#even-computing-a-certificate-costs-sorting-in-the-local-model)
can actually require Ω(n log n) comparisons.

## Model and bound

Let X be all true directed comparisons in a strict order on n labels.
Before learning anything about that order, choose any closure operator
cl on directed comparisons. Given any H ⊆ X with cl(H) = cl(X),
the decoder returns a rank-sized set. It can use the unweighted
matroid and all the coins, and has no other information about the
order. Assume on every order that

    E_coins max_{spanning H ⊆ X} |G − decode(H)| ≤ n/96,

where G is the optimum. This includes decoding from cl(X) alone.
All coins, including the choice of operator, are independent of the
order. It also suffices to guarantee this for inclusion-minimal H,
since we can trim a certificate in public order.

Write R for the longest sequence of true cells in which each escapes
the closure of its predecessors. We may even require consecutive
blocks by first endpoint, each block in decreasing order of second
endpoint weight. Block order is free.

**Theorem.** On a family of sizes n = 12·3^d there is one input with

    E_coins R ≥ dn/64.

In particular the same lower bound holds for the active value of an
integer, normalised, monotone submodular function whose zero marginals
define the closure. For some fixed input the expected value of the
cost parameter n log₂(2+R/n) is Ω(n log log n), as shown below.

This is a barrier to a **parameter bound**. The algorithm for computing
a span might finish much faster than its upper bound. Additional
comparison results, a deliberately informative choice of certificate,
and choosing a closure after preparation all fall outside this argument.

## A matching in every coordinate

Use the [binary translation construction](SHIFT_PAIRS.md#a-hidden-translation).
For r = 3^d it has targets L(i,c), R(i,c) for i in (ℤ/3)^d and
two choices of c. For each translation s put its specified early
auxiliaries first, then all targets, then the late auxiliaries. After
contracting the early group the targets are a basis repeated twice,
paired by L(i,c) with R(i+s,c). In particular when the matching
pairs are adjacent, their orientations are independent choices of
which member wins.

Use just the d shifts eⱼ by unit coordinate vectors. Each matching
Mⱼ has m = 2r = n/6 edges. All are disjoint as sets of edges.
Choose d independent fair bits σ. Order target indices lexicographically,
reversing digit order at coordinate j if σⱼ is set. Break ties publicly.
Call this the **reference order** and put auxiliaries anywhere fixed.
In Mⱼ the two indices differ only at j, so σⱼ reverses every one
of its edges, including the wraparounds. Write Bⱼ for the directed
edges of **all the other matchings** in the reference order.

Here is the useful freedom. Fix σ outside j and hence Bⱼ. There are
orders satisfying Bⱼ that realise **every** sign word on Mⱼ as
adjacent pairs with the matching selected by the auxiliaries.
Sort the pairs by the projection dropping digit j, using the
prescribed digit orders with public tie breaking. Each other matching
edge crosses distinct projected indices in the required direction.
Thus we can orient all the pairs independently without disturbing
Bⱼ. In these orders flipping one sign changes only one comparison
and swaps two memberships. They are auxiliary inputs to the proof.
We will ultimately charge height on the reference orders.

## Which signs must escape closure?

Fix j, the other digits, and any public scan order of Mⱼ. On the
adjacent-pair inputs choose the m signs independently and fairly.
Fix also the decoder and closure coins. Start with Bⱼ. Scan the
matching, keeping each true sign exactly if outside the closure of
Bⱼ and the signs kept so far. Let g be the number kept.

Form a certificate H from **all** true comparisons except the
skipped matching signs. It spans by monotonicity and idempotence.
If one bit flips and the scan skips its comparison on both inputs,
the list of kept cells is identical by replay. All nonmatching
comparisons are unchanged, so H itself is identical. The two answers
are then identical and their combined Hamming loss on this pair
is two.

More explicitly let ℓᵢ be the number of wrong membership bits on
pair i, and aᵢ its keep indicator. Pair sign words w and w' differing
at i. In all cases

    2 ≤ ℓᵢ(w) + ℓᵢ(w') + 2(aᵢ(w) + aᵢ(w')).

Average over sign words and sum over i. Since total Hamming loss
is twice the number of misses, restoring the coins gives

    m ≤ 2 E misses + 2 E g,       E g ≥ n/12 − n/96 = 7n/96.

Only the guarantee on adjacent-pair inputs was used. The scan is
a device for constructing certificates, and its order need not be
available to the decoder.

## Put all the charges into a single legal sequence

Take a uniform random priority permutation of the targets, independent
of everything else. Scan each Mⱼ by the smaller priority of the two
endpoints of each pair. For each j use a fresh auxiliary sign word,
with the *same* closure and the context Bⱼ determined by σ outside j.
Keep a charged cell for the final sequence only if

1. its sign agrees with the reference order, and
2. its first endpoint has the smaller priority in the pair.

Each charge survives with probability 1/4 in expectation. For the
first condition the scan for j is independent of σⱼ. For the
second, interchanging the two priorities preserves the whole scan
order for j and hence its charges, since this is a matching. No
independence between the d scans is asserted or needed.

Now order surviving cells by increasing priority of the first
endpoint and within each row by decreasing weight of the second.
Within any one matching this gives a subsequence of its scan,
since its surviving first endpoints had the smaller priorities.
Every earlier cell of a different matching belongs to Bⱼ. Thus
each cell was charged against a **superset** of its predecessors
in this interleaving. By monotonicity it is legal here too.

The expected length is at least 7dn/384 ≥ dn/64. It never exceeds
dn/6. Averaging over σ gives one fixed reference order attaining
the stated expected height. On that same order the bounded length
is Ω(dn) with constant probability, proving the claim about the
expected logarithmic cost parameter. The argument also works for
column blocks by retaining cells whose second endpoint has smaller
priority and sorting within each column as desired.

## A quadratic bound for local closures

We can say more for the [candidate approach](../batches/CLOSURE_SPAN.md#application-to-candidate-bases).
Suppose each closure works on the directed cells with one fixed
first endpoint, or one fixed second endpoint. Use any number of
such closures, both polarities, and require H to span X for every
one. Suppose the same prediction guarantee holds. This includes
tests reporting which candidate exchange requirements fail, even
with different endpoint assignments for the same directed cell
in different candidates.

**Then some input has expected row-block height Ω(n²)** for the
joint closure, and the same input gives expected Ω(n²) for the sum
of individual ordered lengths in their respective polarities.
Extend each closure to the full ground by ignoring other cells and
always closing them. The pointwise intersection is a closure, since
applying any one constituent to the intersection stays inside its
previous result. A subset spans simultaneously iff it spans for
the intersection.

Use all r shifts and the [random block argument](EXTREMA_SHADOW.md#measuring-exposure-on-paired-inputs).
Independently assign the m blocks of each shift to early, middle
or late buckets with probabilities 1/4, 1/2, 1/4. Order by bucket
with public tie breaks and orient the pairs by fair bits. For each
pair consider both possible
directed cells. Call a direction exposed if some local closure
does not imply it from all comparisons common to the two orders
flipping this pair. This depends on block order and coins alone.
Indeed the relevant closure sees only one endpoint as centre, so
all other incident comparisons are fixed by block order.

On any such input discard the signs of **all doubly unexposed
pairs**. This leaves a simultaneous spanning certificate. In each
local closure at most one of the removed cells touches its centre,
and the other removals have no effect. The decoder sees nothing
about the discarded fair bits. Each costs one expected wrong
membership bit, so the expected number of doubly unexposed pairs
is at most n/48 = r/4 per shift. The expected middle bucket size
is m/2. Summed over shifts, the expected count of
middle pairs with an exposed direction is at least 3r²/4.

### Even computing a certificate costs sorting in the local model

Choose T by retaining each target independently with probability 1/8.
With a fair coin choose one of the following two experiments.

* Put T last. Consider closures centred at the first endpoint.
* Put T first. Consider closures centred at the second endpoint.

Use fixed order outside T. Before ordering T, make an undirected
graph on T. Include an address if in at least one direction some
closure of the chosen type centred at the appropriate endpoint
fails to imply that directed cell from **all other cells of its
star within T**, even including mutually incompatible cells.
The star here has just one direction relative to its centre.
Fix one such witness per included edge.

For each address and fixed scheme coins there are four witness
types in the paired experiment, two signs times two centre choices.
Fix a type accounting for at least a quarter of the probability
of being middle and exposed. Condition on the distinguished block
being middle. For a first-endpoint closure the relevant side
consists of later blocks, and for a second-endpoint closure it
consists of earlier blocks. Independently for each other block
couple its bucket to T so that if either endpoint is retained
it is on the relevant side. This is possible since the chance of a
hit is 1−(7/8)² = 15/64 ≤ 1/4, the probability of the designated
outer bucket. Draw the distinguished endpoints independently, keeping
both with probability 1/64. The type coin matches with probability
1/2.

On exposure with these retentions and choice of type, all the other
star cells within T were present in the comparisons common to both
paired orders. Therefore the witnessing closure still fails to
imply the cell by monotonicity. This coupling can be made separately
for each address since T always has the same marginal law. Summing,
the graph has expected size at least (3r²/4)/(4·64·2).

Now order T uniformly. No relevant star cell pointing outside T
is active, by placement of T. Consequently each graph edge has
its designated directed cell in cl(X) **if and only if** the cell
is true. Here cl denotes the intersection. Every simultaneous
certificate must contain the cell when true and omit it otherwise.
Thus either form of output reveals every graph orientation. On
average half the designated signs are true. These true cells are
individually essential even in the full input and hence legal in
any order. This proves both quadratic parameter bounds by grouping
them as desired or assigning each to its witnessing closure.

The graph is bipartite, with at most 2r vertices per side.
Conditioning on coins, type and T, its orientation entropy in bits
is at least

    Σ_{right vertices v} log₂((degree(v)+2)/2)
        ≥ (edge count)/(2r) · log₂(1+r).

Indeed generate independent continuous uniform scores. Even given
the left scores, the right vertices are independent and each reveals
its gap among its neighbours. The expected sum of squared gap lengths
is 2/(degree+2), the probability that two fresh points are consecutive
among the neighbours and themselves. Apply the collision entropy
bound and Jensen, then concavity for the displayed chord bound.
See [orientation entropy](EXTREMA_SHADOW.md#entropy-of-a-dense-bipartite-comparison-graph).

Averaging gives Ω(n log n) expected comparisons on some input
for **computing any simultaneous certificate or the exact joint
closure**. The comparison algorithm can adapt and share work freely.
This last statement concerns the local model alone. It does not
give a comparison lower bound for unrestricted closures or direct
prediction.

Neither bound applies once we choose the rules after learning where
to compare. On the adjacent-pair promise O(d) preliminary comparisons
identify the shift, after which a linear-size matching suffices.

## Checks

[Lean](../../LinearMatroid/ShiftHeight.lean) proves legality and coverage
of the scan, replay on a skipped flip, the averaged per-bit inequality,
and legality of interleaving subsequences given their other-colour
contexts. The translation representation, averaging over priorities
and assembly of the lower bound are written arguments. The quadratic
local bound is also a written proof.

Run `python3 scripts/check_shift_height.py` for small simultaneous contexts,
exhaustive sign trees with random implication rules and interleaved
legality checks.

[Advice before choosing rules](SHIFT_ADVICE.md) extends both
obstructions to arbitrary sublinear preliminary information, with
a quantitative tradeoff for local rules and ordered reports.
