# Sort only the keys answering many new queries

[Parking early keys](PARKED_EXTREMA.md) gives deterministic linear filtering
for a supplied basis under the circuit exclusion alone at fixed k,t.
The choice of sample is a separate step.

Take p keys and q nonempty subsets, called queries. We want the
minimum of every query in a hidden strict order. In the incidence
graph suppose it is impossible to choose t distinct keys and give
each k queries containing it but no other chosen key. Equivalently
we exclude an **induced** union of t stars with k leaves each,
centred on the key side. Here k,t ≥ 1.

**Theorem (written proof).** Deterministic worst-case

    O(p + q + min(p,q/k) log₂(2t) + kp)

comparisons suffice. Maxima follow by reversal. We may take the
smaller of t and p+1. We can also replace the final kp by the
actual number of extra incidences defined below. Only comparisons
are charged, and the menu searches can be exponential.

For k=1 the [sorted union method](../general/SPAN_FORECAST.md)
applies directly. At k=2 even private singleton queries at every
key need not cost us a permutation. The distinction between the
two orientations of a star matters here.

## A scan allowed to ignore a few requests

Imagine reading the keys from cheapest to dearest. Start with all
queries uncovered. Accept a key if it belongs to at least k still
uncovered queries, and then cover **all** those queries. Otherwise
skip it without changing the covered set. Let W be the list of
accepted keys, with d = |W| ≤ min(p,q/k).

Record the first accepted key at each query if any. Also record
each skipped key as an extra candidate at its then uncovered incident
queries. The true minimum is recorded. At its arrival no earlier
key could have covered this query. Thus comparing the extras to
the first accepted candidate, or just to each other if absent,
takes at most the number of extras, at most (k−1)(p−d).

## A short description of W

Send the masks of accepted keys and covered queries and, for each
accepted key, how many queries it first covered. Unary counts with
terminators cost at most q+p bits. They determine which key covered
which query. Among assignments to incident accepted keys the actual
one uniquely minimises the sum of positions with multiplicity, and
any other assignment with those counts would tie it.

Impose that each assigned key precedes every other accepted key in
its query. In any antichain the k or more queries assigned to each
member avoid the rest of the antichain. The forbidden stars imply
width below t. The next key in W can therefore be specified by
choosing among at most t minimal keys. This costs d ceil(log₂ t)
bits in total, rounded per choice. Send the absolute positions of
accepted keys by another p-bit mask.

## Recovering W even though the scan is order dependent

For a key x predict the first prefix length T(x) at which fewer than
k of its incident queries remain uncovered. This includes the empty
prefix. The description above gives all these dates since only
accepted keys change coverage. T(x) ≤ position(x), since x either
covers those queries or is already below threshold.

Use the [earliest lower endpoint search](../general/SPAN_FORECAST.md#when-may-we-give-up)
with T in place of first spanning time. Maintain a sorted chain
of inserted keys. At each visit choose a pending x whose certified
strict lower endpoint a comes earliest. Replay the threshold scan
on the chain through a, with the lower sentinel meaning an empty
prefix. If fewer than k incident queries of x remain uncovered,
record x as an extra at those queries and drop it. Otherwise probe
an insertion slot, using the same weighted quantile and binary
trees as in the spanning algorithm.

**Invariant.** Every drop is skipped in the true scan. Indeed all
keys through a have already been inserted or dropped. By induction
the old drops do nothing in the true scan, so replay on the chain
through a gives exactly the true coverage through a. If x is dropped
now, coverage can only grow before x arrives. The extra list we
record includes all its actual extras and still has fewer than k
entries. At a probe, T(x) strictly exceeds the lower endpoint.
Consequently a right miss past T(x) forces a drop at the next visit.

The same mass accounting gives O(p+q+d log₂(2t)) comparisons for
insertion. At termination replay the chain, recording its skipped
keys' extras too. The accepted list is exactly W by the invariant.
This proves the theorem. Replaying is structural work.

## A general scan lemma

The scheduling argument only requires irreversible skips. The state
can change arbitrarily on acceptance, provided ineligibility
persists under further accepted updates, skipped keys leave state
unchanged, and accepting x makes x ineligible. The ordered accepted
list and its positions then give the first ineligibility dates. For
example one can accept marginal gains at least k for a monotone
submodular function. The cost of recovering that list is O(p plus
its prefix code length). A separate argument is needed to turn the
skips into answers for any particular application.

## Checks

[Lean](../../LinearMatroid/HeavyExtrema.lean) proves replay, permanent
ineligibility, erasure and safe dropping for abstract scans. The
[checker](../../scripts/check_heavy_extrema.py) exercises every 3 by 3
incidence graph, key order and threshold 1 through 3, branching over
all minimum-endpoint ties and legal probe slots. It tests the coding
and candidate properties independently of the weighted search.
The comparison bound and instantiation remain written proofs.

[Deterministic matroid filtering](../sampling/STAR_FILTER.md) uses
this primitive with a fundamental support as each query.
