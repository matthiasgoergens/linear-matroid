# Go straight to the final gaps

[Public buckets](PUBLIC_BUCKETS.md) gives a modified hard prior with one fixed balanced partition into a tower of buckets, correct after O(n/R) expected deletions.

[Transferring the full prediction budget](GRID_DEFICIT.md) replaces exact solves with noisy predictions and gives simultaneous hardness on long intervals around most labels.

On the hypothetical [hard priors](../prediction/LOCAL_RECORD.md)
we can locate almost every label among a **tower** of pivots in
linear expected comparisons. We never ask when a label would have
left an incremental search.

Write R for the reciprocal record price, C(N) for the absolute
optimal worst-input expected comparison cost of an exact Las Vegas
solver on N, and A(a) for the largest C(N)/|N| through size a.
Orders are strict and cheap first. Structural work is free.

**Theorem.** Spend P expected comparisons preparing an ordered grid
of at most k buckets. Bucket indices are nondecreasing in weight
order and each threshold test costs at most one comparison.
For example use the gaps and singleton pivots of a sorted sample.
Suppose

    a = max(1, ceil(log₂ k)),      max(1,A(a)) ≤ R/40.          (1)

In each bucket contract earlier buckets and restrict to the bucket.
Call a component N of this slice cheap if C(N) ≤ R |N| / 40. Then

* the expected total number of labels in cheap components is
  O((n+P)/R),
* O(n+P) expected comparisons, including preparation, give the
  exact final buckets of all but O((n+P)/R) expected labels.
  The algorithm identifies the omissions.

This includes the [threshold hits](PIVOT_ESCAPE.md) when pivots
occupy singleton buckets. Each hit makes its label a loop or coloop
in its slice. The former sufficient range was doubly exponential
in R. By the [general comparison bound](../general/FUTURE_TREES.md),
(1) holds for large R whenever

    log* k ≤ c R / log₂(2R)

for a sufficiently small absolute c. Preparation still costs P.
Section 4 treats cuts chosen in hindsight.

## 1. Two uses of one short description

Work with **any** order prior conditional on grid preparation.
Choose L ≥ max(1,A(a)) and use L as the cheap rate in place of
R/40. Write h for the number of labels in cheap components.
The algorithm does not receive h.

Apply [whole-cell closing](../general/CELL_CLOSING.md#1-a-price-menu-of-linear-bit-length)
to the full fundamental graph of the true optimum, without erasing
arrows. Insert all vertices of a bucket together. At each bucket end
remove all live components larger than a. Within each removed block
separate old vertices from those arriving now, taking connected
components on each side. These are its pieces. Remaining terminal
components are pieces too.

A component of a bucket slice larger than a **must close on arrival**.
It belongs to a live component at least as large and becomes one
whole fresh piece. Old and terminal pieces have size at most a
and contain only labels of cheap bucket components. A noncheap
component could never have survived its own bucket. Each fresh
piece projects to its original component.

One O(n)-bit message supplies both of the following objects.

1. A partial address vector giving the exact bucket of each label
   in a noncheap component and a blank on every other label.
2. A threshold test per vertex certifying all interpiece exchanges
   when the tests at their two endpoints are settled.

Send the basis, spanning tree degrees in unary per vertex and the
fresh mask. Recover blocks by any acyclic degree realisation.
Crossing arrows go forward, so balancing on each true block prefix
forbids decoded crossings. The edge count forces the original
components. Only blocks larger than a need a closing date, a bits
each. Send the noncheap mask too. On its support the closing date
is the exact bucket.

For the second object number buckets from zero. A winner in a
block closed at j uses the boundary p = j if old and p = j+1 if
fresh. Every outgoing interpiece edge x → y satisfies

    bucket(x) < p(x) ≤ bucket(y).

An old source can point to the fresh side or a later bucket.
A fresh source must point beyond its closing bucket. Terminal
winners have no outgoing interpiece edges. For each outsider y use
the maximum p(x) on incoming interpiece edges, or zero if none.
Test whether each bucket is at least its proposed boundary.
Two resolved tests certify the exchange by bucket order, also in
the reversed dual. No numerical ranks are queried.

## 2. Concentrate comparisons on the unresolved rows

Locate labels in public order using the posterior of the partial
address vector. At a label repeat the following steps.

* Stop without an address if its blank probability is at least
  1/2. Count this as an omission.
* Otherwise condition temporarily on nonblank. If an address has
  conditional mass at least 1/3, test equality using at most two
  comparisons. On success keep the certified address and finish
  this label, even if it was actually blank.
* Otherwise split the conditional address distribution by a threshold
  with both masses at least 1/3. Test the threshold.

Update the full posterior after each trial. Equality trials succeed
with probability at least 1/6, so cost O(n) in expectation. A split
gives at least half the binary entropy of 1/3 in information about
the message. Whether this coordinate is nonblank is itself a
function of the message. Conditional on nonblank the answer is
determined by the message and has both probabilities at least 1/3.
The chain rule pays all split trials from O(n) bits. At every
omission the conditional blank probability is at least half, so
the number m of omissions satisfies

    E m ≤ 2 E h.                                               (2)

The search does not identify cheap components. Known addresses
already answer **every** forecast for their labels. Apply the
[row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) only to the
m remaining targets, with all 2^B messages for B = O(n) bits.
Use depth ceil(1024 (m+B)/m) for m positive and skip this step
for m zero. The cost is O(n), and on the true message at most
m/1024 vertices have unresolved tests. There is no n/1024 additive
loss. This is the reason for the first search.

## 3. Pay for smaller solves out of the decisions

Search both polarities for the [disjoint nomination witness](../general/CELL_CLOSING.md#2-find-a-public-family-of-disjoint-small-or-easy-problems).
In the chosen orientation take any basis, suspend at most floor(m/1024)
outsiders, and group some basis rows with disjoint lists of live
outsiders. Include every exchangeable live outsider whose comparison
with a row in the group is uncertified. For each group contract the
other basis rows and restrict to this group and its list. Let q be
the total number of grouped rows and S the sum of C on the resulting
projections. Maximise

    q − S/(4L)

including the empty choice. This is a public optimisation. Finite
comparison trees and minimax suffice to calculate C. Solve only
the maximising projections and report their winners in the chosen
orientation. By nomination they all win after suspension. Thus
there are q distinct reports with e ≤ m/1024 errors. The expected
additional cost given the search transcript is at most S.

For a witness use the true basis in the polarity with at least h/2
winning labels among cheap components. Omit unresolved winners
and suspend unresolved outsiders. Use each cheap piece with retained
winning rows as a group and list its live outsiders. Interpiece
arrows are certified outside the exceptions. Here cheap pieces
consist of all old and terminal pieces and the fresh pieces from
cheap components. Their total size before exceptions is h. Their
total cost after exceptions is at most Lh. For old and terminal
pieces use the size bound, for fresh ones use absolute cost
monotonicity under minors. In the dual the projections are duals
of the same pieces, preserving costs. Therefore pointwise

    q − S/(4L) ≥ h/4 − m/1024.

Together with (2) this gives, for every prior,

    E [q − 16e − S/(4L) − m/32] ≥ E h / 8.                    (3)

Only the searches before solving projections have been charged
O(n) expected comparisons. On the record choose L = R/40. Its
inequality applied to the reports gives

    0.1735 E q ≤ (P + O(n) + E S)/R + 2.001 E e.

Since S/(4L) = 10 S/R, (3) implies

    E [h + m + q + S/R] ≤ O((n+P)/R).

This proves the theorem. For address recovery alone stop after
the first search. Its expected omission bound follows from the
hypothetical continuation.

## 4. Dividers chosen after seeing everything

Take any k ≥ 1. Choose s independent uniform labels with replacement
and sort distinct choices. Suppose s log₂(2s) = O(n) and (1) holds
with 2s+1 in place of k. For each order allow a helper to choose
up to k consecutive intervals. Let H be the maximum number of
labels in slice components costing at most R/80 per label. Then

    E H ≤ O(n/R + kn/(s+1)).                                  (4)

In particular take s = ceil(kR) whenever the two assumptions hold.
For sufficiently large R this includes log* k ≤ c R/log₂(2R)
after decreasing c. Indeed R ≤ A(n)/0.1735 by the record applied
to an exact solver. Hence log* n ≥ c' R/log₂(2R) by the general
upper bound, leaving ample space for sorting this sample.

Fix an order and an attaining partition before drawing the sample.
In the grid of sampled singletons and gaps, discard buckets straddling
one of its dividers for this count only. The expected number of
discarded labels is at most 2kn/(s+1). On either side of a divider
the probability the first j labels are missed is (1−j/n)^s.
Sum over j and bound by the integral from 0 to n.

Refine the attaining partition by the grid. For **any** ordered
partition of a matroid N the sum of the absolute exact costs of
all slice components is at most C(N). Choose independent hardest
input laws for those components by finite minimax. Concatenate
in slice order with components in a fixed order within each slice.
The output restricted to each component is its own optimum. Fixing
all other orders leaves an exact solver for that component using
only its internal comparisons, since cross comparisons are fixed.
Average and add. This proves the cost inequality.

Inside each helper interval, refinement acts separately on the
original direct summands. Apply the inequality to the H counted
labels, summand by summand. Refined components costing more than
R/40 per label can cover at most H/2 of them. On nondiscarded
buckets the refined slice is exactly the ordinary grid slice,
since it contracts the same prefix. Thus at least H/2 minus the
discarded size counts in the grid theorem. This proves (4).

## What remains

At k=n singleton buckets would settle every label. The hypothesis
then asks for a substantial rate drop already at size ceil(log₂ n).
A slowly diverging comparison rate need not have this drop. The
argument sidesteps timing but still needs cheap solvers for old
and terminal pieces. It gives no unconditional linear bound.

[Lean](../../LinearMatroid/DirectGaps.lean) checks the budget and
score inequalities, two boundary tests, immediate closure arithmetic
and the last refinement estimate. The entropy search, matroid
construction and minimax steps are written arguments.
