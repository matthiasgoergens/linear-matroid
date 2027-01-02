# Replay a whole group from its latest sampled member

[Many exchangeable lists](CUBE_SEARCH.md) give an exact solver with one information bound for all adaptively chosen minors.

[Exchangeable lists](EXCHANGE_VIEWS.md) force rare agreement between sparse suborders even when every matched pair can be swapped independently in a basis.

[Hidden tiers](HIDDEN_TIERS.md) handles adversarial moves, erased samples and unknown per-label rates.

The [sparse sampling extension](TOWER_REPLAY.md) allows adversarial erasures even when the sampling rate tends to zero.

[Charging individual streams](STREAM_REPLAY.md) permits arbitrary dependence among k streams with uniform internal orders for O(n L(k)) comparisons.

A sample can be very sparse. Write

    H(d) = 1 + log* d,     L(d) = ceil(H(d) log₂²(2H(d))).

We show that sampling one label in d costs **O(L(d)) per label**
plus an information term, uniformly in d. The previous
[sparse-view proof](VIEW_REPLAY.md) paid an exponential in d
through repeated nominations. Here every sufficiently large group
has a single proxy that answers many adaptive requests. We can
afford to solve the small groups as ordinary matroids.

All results concern strict orders on arbitrary matroids and count
only comparisons. The deterministic tree may use the order prior
and must be correct everywhere. The bounds are in expectation
under that prior. No samples are supplied to the tree.

## Two consequences

* Take two uniform disjoint samples of size t, 1 ≤ t ≤ n/2.
  Let J be the mutual information in bits between their induced
  orders conditional on the two masks. Exact optimisation costs

      O(n L(ceil(n/t)) + J).

  In particular if [record rates](../rivals/HARD_SPLITS.md) R diverge,
  whenever L(ceil(n/t)) = o(R), the two suborders share Ω(nR)
  bits even conditional on any preliminary transcript costing
  o(nR) expected comparisons. Thus the density can be the reciprocal
  of a tower of twos of height floor(√R). This strengthens the
  density range for exact views, without claiming the erasure
  guarantee of [robust replay](ROBUST_REPLAY.md).

* Suppose keys are functions of independent sources, with each source
  feeding at most r keys. The expected cost is O(n L(r)), with an
  absolute constant. More generally give each key x a public rate
  0 < pₓ ≤ 1, with sum at most 1/4 over the keys reading each source.
  For a target order law P and such a reference order law Q the bound is

      O(Σₓ L(ceil(1/pₓ)) + KL(P || Q)).

  Thus concentrated sharing can be cheap. For example allow n/(log* n)²
  exceptional keys reading one common source, all remaining sources
  feeding at most four keys. Assign the exceptional keys rate 1/(16n)
  and the rest 1/16. This gives linear expected comparisons under Q
  even if the exceptional keys encode an arbitrary joint order.
  The rates need no relation to the number of sources each key reads.

The first claim uses the result on each posterior after the
preparation, drawing samples independently of it and the order.
Appending those trees must cost at least nR including preparation.
A tower height floor(√R) fits for large records by the
[general upper bound](../general/FLOOD.md) and R ≤ O(L(n)).

## A common criterion

First take a single integer d ≥ 1. A view Y supplies a hidden
subset and its induced order, possibly with other information.
Allow either of these tests, requiring coverage conditional on
**each** supported input order.

1. One view hits every d-set with probability ≥ 3/4. For any
   deterministic comparison transcript T assume

       I(T ; Y) ≤ H(T)/4 + B.

2. Two views hit every d-set with sum of hit probabilities ≥ 3/2.
   Use B = I(Y₁ ; Y₂). In particular one can take B ≤ J + 2n by
   giving both masks to both views. Uniform disjoint samples work
   at d = ceil(2n/t), since a given sample misses with probability
   at most exp(−td/n). Conditions on nonexistent sets are vacuous.

The comparison bound is O(n L(d) + B). The constant multiplying B
does not grow with d. Only the local solves below use L, so one
can replace L(d) here by a uniform expected per-label comparison
bound for arbitrary matroids on at most 16d elements, at least one.

## One visit of size s

Use the [posterior gap experiment](VIEW_REPLAY.md#one-visit) with
a sufficiently large **absolute** integer m. In public order each
label reports a bin of gaps among the current sorted pivots.
Isolate gaps with posterior mass greater than 2^(−m) and insert
on those hits. Pack the remaining consecutive gaps greedily into
bins of mass at most 2^(−m), starting afresh after each isolated gap.
All gaps, even impossible ones, are included. Adjacent packed bins
in a run have combined mass above the threshold, so m+5 comparisons
suffice by binary search. Every noninsertion gives at least m bits
of conditional surprise. Write q for the final pivot count.

Index the final chain from one. The slot p(x) counts final pivots
strictly cheaper than x, even when x became a pivot. Its reported
bin defines a bracket [l(x),u(x)] of final slots, using the indices
of the bounding pivots at report time. Thus p(x) lies in the bracket
and every slot there replays the same report. This convention places
a pivot just before its own copy.

On the true optimum's directed fundamental graph run the hidden
[expiry sweep](../prices/EXPIRY.md). It gives dates t(x) with

    p(x) ≤ t(x) ≤ u(x),

and each exchange x → y has equal dates or t(x) < p(y).
Use the connected components induced by each date as groups.
Every crossing goes strictly forward in date. No group need be a
weight interval.

**Read the groups before reading any reports.** Send the optimum
and degrees of a spanning forest within the groups in O(s) bits.
Order groups by date, breaking ties arbitrarily. There are no
edges between distinct groups tied in date. Any forest of the same
degrees has zero sum of head minus tail group indices, hence stays
internal. Its edge count forces the same components. This
[degree decoder](../../LinearMatroid/SealForest.lean) needs neither
dates nor brackets. This order of decoding matters since the reports
themselves determine the brackets.

**Replay.** In any group of size > 16d, mark its last d labels
in true order as witnesses, for analysis only. If the view contains
a witness, its latest sampled group member y can replay every x
before the last d. Indeed

    l(x) ≤ p(x) ≤ p(y) ≤ t(y) = t(x) ≤ u(x).

Send a mask of the rows to replay this way. The decoder knows y
from the group and the view, without knowing the witnesses.
Send the final pivot insertion tree shape and the merge of the
sample with the pivots, sample copy first on ties, in O(s) bits.
As in [coarse replay](COARSE_REPLAY.md#a-code-for-all-cuts-of-a-growing-chain)
the shape gives each pivot's final index as it arrives. The slot
of y therefore determines the report even though the identities
of future pivots may depend on it. Send every other report in m+5
bits. Reverse the sample order in reversed dual calls.

## Pay for small groups only on progress

Let M be the number of labels in groups of size ≤ 16d. Neither
the groups nor M are public. Put η = 1/2048. Run the expiry
probes with accuracy η. After O(s) comparisons every crossing
outside ηs exceptional vertices is certified forward for the true
groups. The probes depend only on the final chain and brackets.

Maximise the [row score](../certificates/ROW_BLOCKS.md) z = w − 3h
over both polarities, all bases, w retained rows and h suspended
columns, with component cap 16d. Then

    z ≥ M/2 − 35ηs.

Indeed use the true basis in the polarity with more rows in small
groups. Drop exceptional rows, suspend exceptional columns and
keep only the remaining rows in small groups. Even 3ηs suffices
for the loss. The weaker constant matches the row bound.

Also run [chain sandwich](CHAIN_SANDWICH.md) to certify ≥ q − ηs
labels. Allow the row option only if z ≥ ηs. Choose the larger
saving f between the chain certificates and the available z/2.
For the chain option recurse after fixing those decisions. For
the row option solve the local components, sample half the reversed
dual restoration core recursively and filter, then recurse on the
residual. Expected child size sums to at most s − f for each input
by the row reduction. A zero saving can leave an unchanged child.

The following inequalities hold pointwise.

    q ≤ f + ηs,       z ≤ 2f + ηs,       M ≤ 4f + 72ηs.
    q + M ≤ 5f + s/8.

Thus at least 13s/16 − 5f nonpivots are eligible for replay after
also excluding the last d of each large group. The extra local solves
have total size ≤ 4096 f, since we run them only on taking a row
option worth at least ηs/2. This last check keeps the local solver
cost out of the coefficient on information.

## One information charge over the recursion

Use the [capped traversal](VIEW_REPLAY.md#one-information-bill-for-the-entire-run).
Before starting a visit that would exceed total visited volume
n ceil(log₂(2n)), abandon the computation and sort the original
input. Let V,F,Q be expected sums of s,f,q over started visits.
Then F ≤ n by telescoping conditional child sizes. For interrupted
sample solves define the hypothetical remaining child with the true
sample answer, omitting unstarted children only decreases the sum.
Fallback costs O(V) in expectation since reaching it requires
volume greater than the cap minus n (handle n ≤ 2 directly).

Let T be the full pre-fallback comparison transcript, conditioning
all information quantities on an independent random tape. The
views do not see or affect the tape. Put h = H(T). The posterior
uses only past replies and coins, so h ≥ m(V−Q). Let Z count expected
replayed nonpivots summed over views. The entire run, including all
witness sets, is fixed given the order and tape before exposing any
view. Therefore for k = 1 or 2 views

    Z ≥ (3k/4)(13V/16 − 5F).

Send ordinary comparisons literally and gap reports as above.
All non-gap costs in expectation and all coding overhead sum to
A ≤ C V + C n L(d) for an absolute C independent of m,d, by the
local volume bound. This includes random filtering, chain probes
and the local solves. The whole transcript can be followed from
each message and the tape, so

    Σᵢ H(T | Yᵢ) ≤ m(kV − Z) + A.

For one view, 3h/4 ≤ H(T | Y) + B. For two, h ≤ Σᵢ H(T | Yᵢ) + B
by the chain rule and nonnegative conditional mutual information.
These inequalities hold for each fixed tape before averaging.
Using Q ≤ F + V/8 and the hit bound gives respectively

    17mV ≤ 64(A+B) + 288mF,
     3mV ≤ 32(A+B) + 272mF.

Choose m large enough to absorb the CV term. This proves the
bound including the gap comparisons and fallback. Almost every
tape terminates correctly on every order by finiteness, so one
tape attains at most the mean cost. The posterior tree may have
arbitrary correct branches on histories of probability zero.

## Nonuniform sampling and source sharing

Allow public integers dₓ ≥ 1. Require the same coverage for a set
D whenever |D| ≥ max_{x in D} dₓ. Then replace n L(d) in the
criterion by Σₓ L(dₓ), still paying B once.

Use [geometric tiers](../prices/CHAIN_TIERS.md#charging-only-for-lists-that-survive).
Give x the least tier j ≥ 0 with L(dₓ) ≤ 2^j. At that stage work in
the current residual matroid. Let A be all labels in tiers ≤ j
still present and C the rest. Solve on A twice, once with C
contracted and once deleted. Contract the former winners and
delete the latter losers. These decisions lift by greedy prefix
inclusion. At most |C| members of A survive by the difference of
the two ranks. The final stage decides everything.

Use threshold d equal to the largest dₓ on A throughout both
solves. Every d-set encountered meets the stated condition. If
necessary skip empty A. For tier counts nᵢ the total starting size
of these two calls at j is at most 2 Σ_{i≥j} nᵢ. Thus the sum of
their starting sizes weighted by 2^j is O(Σₓ L(dₓ)). In the traversal
proof sum savings separately within each call, giving this same
bound on the expected sum of f L(d) and hence on costs of local
solves. Use one global volume cap as before, with one global
fallback. The gap experiments use the posterior given **all**
earlier stages. The masks need no independence from that history.
Fix the input and tape first, use coverage on the resulting witness
sets, then bound information once for the entire transcript.
Charging B for every invocation could lose the conclusion.

For the source application, independently sample labels at their
rates pₓ. Take dₓ = ceil(2/pₓ). Each required set D has total rate
at least 2 and hence miss probability ≤ exp(−2). Lift the target
order to source values using the reference conditional on the order.
The divergence from the product reference is exactly KL(P || Q).
Every source is exposed with probability at most 1/4 by a union
bound. The [coordinate information argument](THIN_VIEW.md)
gives

    I(T ; Y) ≤ (H(T) + KL(P || Q))/4.

Indeed condition the lifted source vector on T. Its divergence from
the reference product splits into nonnegative chain-rule terms.
Projecting to exposed coordinates costs at most the sum of their
terms because removing conditioning only decreases mean divergence.
Exposure is independent of the lifted vector and transcript. Average,
and use that the sample order is determined by the exposed values
and mask. This proves the first section with pₓ = 1/(4r) for
uniform sharing, and the general form since L(2d) = O(L(d)).

The same proof works if a random mask of keys can be evaluated by
an independent random choice of source sets with exposure ≤ 1/4
and the stated coverage, even without an incidence bound. One
needs only the relative order within the mask.

## Scope

The result leaves the arbitrary-prior question open. Taking t about
n/log n makes J automatically O(n) by the size of either suborder,
but L(log n) has the same asymptotic order as L(n). A bound uniform
in d would need a new way to handle the small groups.

[GroupReplay.lean](../../LinearMatroid/GroupReplay.lean) checks the
decoded proxy implication, the common suffix witness, the small
group and local solve arithmetic, and both final scalar inequalities.
It uses [expiry](../../LinearMatroid/Expiry.lean) and the degree
decoder. The entropy arguments, tier composition and recursive
algorithm are mathematical proofs.

The [four-label check](../../tools/check_group_replay.py) exhausts
forward directed graphs, pivot sets and admissible upper endpoints.
It checks that the degree message fixes the partition before the
pivot set is known, then tests all sample masks. The 34,624 cases
give 544,544 proxy checks, including 203,776 comparisons where
the proxy itself is the pivot.
