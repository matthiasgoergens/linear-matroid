# Deterministically enforcing the predictions of a causal code

There is a worst-case version of [group forecasts](GROUP_FORECAST.md).
It gives an actual comparison algorithm. We can also include
[price contacts](PRICE_CONTACTS.md) and [online merges](ONLINE_MERGE.md)
in the same comparison run. No distributional hypothesis or
minimax step is needed.

## A simultaneous preparation theorem

Fix an order of processing the n labels, an integer K ≥ 1 and
0 < ε ≤ 1. A public menu has at most 2^C group descriptions with
at most s occurrences and e links each. These are the two layers
of groups between source and target labels in GROUP_FORECAST.
Roles are included or can be specified by another n bits.
There is a single deterministic preparation using

    O((n + C + s log₂(K+2) + e)/ε)

comparisons. It builds a sorted chain and gives every omitted
label a bracket between chain elements or sentinels. For **each**
menu entry giving only true directions there is an exceptional
set of at most εn labels such that every linked pair outside it
satisfies at least one of the following.

* Its direction follows from the comparisons.
* Both endpoints were omitted. The later bracket lies strictly
  inside the earlier one at both ends and has fewer than 1/K
  as many actual ranks.

In particular this works if the graph descriptions depend on
the unknown basis. Only a finite public menu is needed. The
exceptional set can depend on the entry. There is no promise
that the algorithm finds the right entry or the exceptional set.

## From messages to marks

Here is the general mechanism, extending the [forecast-slot
construction](PRICE_CHAIN.md#1-insert-only-at-forecast-slots).
Give a fixed decoder a tape of at most D bits. At each arrival it
may predict one absolute rank in [1,n] or abstain. It sees the past
reports and insertions, and the identity of the current label.
It must commit before the comparisons for that label. It may use
tape bits giving the actual ranks of earlier insertions. Those
bits count in D. Require a finite decoder on all tapes, with
invalid tapes allowed to abstain. Unweighted computation is free.

For any integer b ≥ 1 spend at most 2bn comparisons. With the
resulting brackets, for every valid tape, the number H of omitted
labels whose bracket contains the predicted rank satisfies

    b H ≤ D + 1 + n.                                           (1)

Give unit mass to every bit string of length at most D, fewer
than 2^(D+1) in all. Initially the chain is empty. At an arrival
run each decoder and turn its rank z into the slot immediately
before z, counting the retained ranks strictly below z according
to that tape. Ignore impossible predictions. For a valid tape,
if the eventual open bracket contains z, that slot is among its
gaps. This holds even if z is the rank of an internal chain
pivot. Use original rank coordinates for this step, reflecting
a reverse prediction back first.

Let W be total mass and F = 2^b. Scan slots from left to right
accumulating forecast weights. When the sum exceeds W/F mark
the current slot and reset to zero. Thus there are fewer than F
marks and every consecutive run of unmarked slots has mass at
most W/F. Binary search the marks to test if the true insertion
slot is marked, using up to two comparisons per tested slot.

On a hit insert the label in its certified slot. On a miss report
the full intervening run of unmarked slots and omit the label.
The bracket uses the two outer boundaries of the run. Multiply
by F the weight of each record predicting a slot in that run.
The total at most doubles per step. Every success counted in H
multiplies its tape's weight by F. This proves (1). The tape
witnessing any particular conclusion can be chosen after seeing
the whole execution.

No stochastic assumption on the report bins was used. There is
also no requirement that a forecast be correct on some other
run. In particular a decoder can be useful only for the reports
that its own presence helps determine.

## Applying the mechanism

Use the group decoder with insertion ranks encoded by the
[ordered tree](PRICE_CHAIN.md#2-the-rank-bill-is-linear-even-for-adaptive-retention)
in 2n+1 bits. Its other tape fields are the graph and roles,
target marks, grid classifications and the replay words.
For example the following bound suffices with g = ceil(log₂(K+3)).

    D = C + 6n + 1 + (2+g)s + 2e.

Each valid description can mark **every** later endpoint of a
mutual nonnested pair of omitted labels. A low or high prediction
depends only on the tape and the past. The decoder learns the
current report after the comparisons, then updates its record
lower bound and classifies that report's grid for future uses.
A hit needs only the insertion data. Thus (1) applies with
b = ceil(3(D+1+n)/(εn)) for n > 0. Remove at most εn/3 labels
for this entry. The case n = 0 needs no work.

Two final searches give the stated comparison guarantee.

1. For each off-chain label a valid entry specifies an extremal
   chain neighbour, if any. Use its last adjacent winner if the
   label is a loser and first adjacent loser otherwise. Settling
   this comparison implies all incident chain directions by
   transitivity. Apply the [row lemma](CHAIN_PROBE.md#the-row-lemma)
   to all entries, including the roles. This costs O((C+n)/ε)
   comparisons and leaves at most εn/3 more exceptional labels
   per entry. Chain-chain directions are already known.
2. Include in each record a mask for the first exceptional set
   and the actual insertion tree. Thus the record knows the
   nonnested pairs among omissions, including actual rank counts.
   Outside the mask no such pair is mutual. Apply the
   [mutual sweep](MUTUAL_BRACKET.md#two-uses-of-the-word) with
   the free matroid and zero passes to these pairs. Its word has
   at most n retirements, one bit each. The row lemma on this
   enlarged menu costs O((C+n)/ε) comparisons and settles all
   requested directions outside at most εn/3 further labels.

This proves the theorem. The second alternative is a real gap.
Long chains of shrinking intervals are possible and the graph
of the remaining directions need not be disconnected.

## Scope of the generic step

Other causal decoders can share the same marks by including an
initial decoder index in D. For instance the price-contact
decoder forecasts a list of at most K+2 intervals using the
**current** partition. To use it here, replace its heavy-interval
test by the fixed grid on the old common range and send the
index of a grid point in the new report. The two endpoints and
K equal-piece starts suffice. If the new interval meets the old
range and is not strictly internal it contains an old endpoint.
Otherwise the size condition hits a grid point. The online merge
decoder already returns thresholds before seeing the new bins.
The resulting bounds depend on the maximum tape length, not the
number of retained labels. This mechanism does not convert a
noncausal encoding of whole transcripts into forecasts.

[ForecastChain.lean](../../LinearMatroid/ForecastChain.lean) checks the
mark count, the mass bound on any unmarked run, the slot inequalities
and the ledger inequality given the surviving record's weight.
[GroupForecast.lean](../../LinearMatroid/GroupForecast.lean) checks the
high-request replay. The composition and simultaneous preparation
are written proofs.

[Saving a rejected rank](WIRE_FORECAST.md) extends the grouped
argument to arbitrary depth, with a logarithmic cost in path
length per wire.

[Grouping overlapping offers](CAP_PACKING.md) obtains the nesting
guarantee on every matroid in O(n log log n) deterministic comparisons
for fixed parameters.

[One forest for truthful lists](FOREST_LISTS.md) gives the matching
worst-case menu bound at linear volume and reduces the deterministic
nesting cost to O(n log₂(2+log* n)) at fixed accuracy.
