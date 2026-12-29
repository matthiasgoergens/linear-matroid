# Randomness in one coarse partition suffices

Draw a uniform order on n labels. After inspecting it, an adversary
can rearrange **every** label within distance n/R of its original
position. We can still optimise any matroid in O(n) expected weight
comparisons. Here R ≥ 2 is an available expected comparison rate
per label for arbitrary minors up to size n, for instance
O(H log₂(2H)) with H = 1 + log* n by [future trees](../general/FUTURE_TREES.md).
Only comparisons count. The algorithm sees only the edited order
and is correct everywhere. This is an average over the original
draw and the algorithm's coins.

In fact the order within each of about R consecutive equal buckets
can be completely arbitrary, with a further bounded amount of mixing
between nearby buckets. A second version allows errors of order
n/(R² log R) at **each prefix**, even if different labels make
arbitrarily long jumps at different cuts.

The [full entropy bound](ORDER_ENTROPY.md) alone can charge nearly
n log n missing bits for arbitrary bucket interiors. The
[dictionary bound](CUBE_DICTIONARY.md) charges for deleting labels,
which can also be expensive here. The new ingredient is to encode
only the labels close to their own greedy thresholds.

## A noisy cell theorem

Use a strict order π with positions p(x) from 1 to n. Take a power
of two 2 ≤ t ≤ n and a hidden vector X of n numbers in 1,...,t with

    |X(x) − t p(x)/n| ≤ a

for some fixed a ≥ 1. Write D = n log₂ t − H(X). The vector
need never be computed. No independence between labels is assumed.
For any prior, the same algorithm for fixed t and terminal solver
uses expected comparisons

    O_a(n + D log₂ t + R(n/t + D)).                         (1)

In particular take R ≤ t < 2R and D = O(n/R). Here and below
a rate bound includes the algorithm's internal expectation on
each input, so fresh calls work on arbitrary conditional laws.

### Counting labels near a transition

Let y(x) be the first predecessor in the scan of the other labels
whose inclusion makes their prefix span x. Ignore loops and coloops.
Write d(x) for the distance between x and y(x) in π. For every
1 ≤ s ≤ t,

    E #{x : d(x) ≤ n/s} = O_a(n/s + D).                    (2)

Consider just the losers in this set and call them S. Send S and
all X values off S. For any x in S, use the visible labels to find
the first cell b such that the labels through b span x.

Why does this work simultaneously? At every true prefix removing
all of S preserves its span. Indeed each removed label was spanned
by earlier labels, so induction on the prefix replaces every one of
them. At true position p(y(x)) the prefix spans x, and before then
it does not. Hence

    |b − t p(y(x))/n| ≤ a.

For the upper bound all visible labels through the transition are
present by that cell cutoff (round down). For the lower bound all
visible labels through b have true scaled position at most b+a.
Thus X(x) is in [b−2a, b+t/s+2a], at most w = (4a+2)t/s
possibilities, regardless of the other missing values.

Let m = E |S|. Subadditivity and concavity give
H(S) ≤ n h₂(m/n) ≤ m log₂(en/m), where h₂ is binary entropy.
Condition on the mask, then the visible cells. We obtain

    n log₂ t − D ≤ m log₂(en/m) + (n−m) log₂ t + m log₂ w,
    m log₂(m s / ((4a+2)e n)) ≤ D.                           (3)

Either m ≤ 2(4a+2)e n/s or m ≤ D. For winners use the reversed
dual and cells t+1−X. The noise increases by at most 1 when
t ≤ n (we assume this throughout). Complementary greedy membership
as the label is inserted at varying positions gives the same
transition label. This proves (2). The stronger implicit estimate
(3) is useful for large deficits.

### The solver

Run the [lazy median algorithm](ORDER_ENTROPY.md) for 2 log₂ t
levels. In each current minor discard loops and contract coloops,
then split at the median of its remaining labels. Contract the
cheaper side and pivot for the dearer child. The pivot wins exactly
if it increases rank over the cheaper side. On reaching the cutoff
strip loops and coloops once more, then solve the surviving minors
with the rate R algorithm.

At depth 2j a remaining label still has its original transition
partner in its buffer by [threshold persistence](../pivots/LAZY_PIVOTS.md#an-invisible-stopping-boundary).
A buffer containing a label at distance greater than n/2^j spans
more than n/2^j original positions. The spans are disjoint and
each buffer contains at most n/4^j labels. Hence far buffers cost
at most n/2^j labels. All others together have expected size
O_a(n/2^j + D) by (2). The next depth cannot increase total size.
Sum the geometric series and apply the same count at the cutoff
to get (1). No comparison to a numeric cell boundary is used.

## Three ways to supply the hidden cells

Take t the next power of two at least R. For the applications assume
t² log₂(n+1) ≤ n, as holds eventually for the rate above. Bounded
small sizes can be absorbed into the comparison constant.

* **Displacement.** For a uniform clean order σ let X be its
  positions rounded up to t cells. These assignments are uniform
  given the balanced counts. Their deficit is at most t log₂(n+1)
  since a balanced multinomial coefficient is maximal and there
  are at most (n+1)^t count vectors. Moving each label by at most
  n/R gives a ≤ 3. This includes arbitrary reversal inside every
  block of length at most n/R.
* **Prefix errors.** At the t−1 cuts floor(jn/t), let k be the mean
  number missing from a clean prefix in the corresponding presented
  prefix, averaged over cuts and draws. Use the presented cells as X.
  The expected number h of labels changing cells is at most 2tk
  by summing symmetric differences. To recover the clean cells send
  the changed mask and their old values. Thus

      D ≤ t log₂(n+1) + h log₂(e n t/h).

  This is O(n/t) when k = O(n/(t² log₂ t)). The same conclusion
  holds if the expected sum of absolute position changes is
  O(n²/(t² log₂ t)). In this case start with the clean cells
  and change only those moving more than n/t positions to their
  presented cells. Markov's counting bound gives the same h budget
  and a ≤ 2.
* **A soft drain.** Insert the fixed labels with a uniform random
  weight order,
  then drain by the [first-report contract](../heaps/DRAIN_GREEDY.md).
  Flatten newly reported sets in any order, ignoring repeats and
  empty reports. After j extracts the clean first j are included
  among at most j+εn reported labels, so at most εn are missing
  from the flattened first j. Apply the prefix result when
  ε = O(1/(R² log₂ R)). The solver optimises for the flattened
  order given only comparison access to it. It does not recover
  the clean optimum, charge for running a heap, assume any lifetime
  bound on corruptions, or obtain a fixed-ε worst-case algorithm.

## A necessary condition for hardness

Let R now be the actual record rate, attained on n labels, and take
a minimax hard prior along diverging records. For any power of two
t tending to infinity with log₂ t = o(R), running the first
2 log₂ t levels costs o(nR) deterministically. At the cutoff the
expected number remaining must be n−o(n), since the terminal solver
costs at most R per label. The far-buffer count therefore forces
n−o(n) labels in expectation within n/t of their transition.
Apply (3) to the larger side in expectation. Every noisy cell
description as above has

    D ≥ (1/2 − o(1)) n log₂ t.

More precisely replace 1/2 by max(rank,corank)/n up to o(1).
Thus even after adding arbitrary bounded cell noise, half or more
of the coarse information is missing at **every** such scale.
This alone does not rule out hard priors. Even randomly ordered
blocks consisting of fixed parallel pairs have that much redundancy
and are easy to solve.

### Exact cells give an even stronger restriction

For exact balanced cells at the record, the entropy itself is
**O(n)** all the way to log₂ t ≤ cR for an absolute c > 0.
This also follows in spirit from [direct gaps](../pivots/DIRECT_GAPS.md),
which uses a different record and can handle far larger grids
with omissions. Here is a short argument for ordinary minimax.

Use buckets of size ceil(n/t) with a possibly short last one,
and call their assignment Y. The same proof works for floor(jn/t)
cuts by taking the union of offsets via the following device.
Use the [prefix menu](../pivots/PREFIX_MENU.md) algorithm with b
equal to ceil(n/t) on the actual balanced bucket proposals, weighted
by their probability. It outputs the exact b-grid. Each resulting
block meets only a bounded number of desired buckets, so a constant
number of linear selections per block gives the desired grid.
The expected total cost is at most C(n + H(Y)).

In the resulting ordered minors let q count all labels in components
of size at most d = ceil(log₂ t). Sort them at cost O(q log₂(2d)).
Solve the rest at rate R. Hardness then forces

    (R − O(log₂(2d))) E q ≤ C(n + H(Y)).

Conversely encode Y by the [split forest](../general/SPLIT_CODE.md).
Use the true basis and the forest degrees for edge lengths equal
to the difference of bucket numbers. Send one flag per forest edge
to keep just its zero edges. They span exactly the components in
each bucket. Send one bucket number per resulting component. Thus

    H(Y) ≤ 5n + d (n/d + E q).

Taking c small absorbs the entropy term and proves the claim,
as well as E q = O(n/R). Arbitrary noise within a constant number
of cells adds only O(n) bits. This last observation concerns noise
around the floor(jn/t) cuts. Rounding every bucket size up instead
can accumulate a drift, which is why the exact offsets matter.

[CoarseThreshold.lean](../../LinearMatroid/CoarseThreshold.lean)
proves simultaneous removal, the noisy transition bound and the
decoding window using the rank axioms. The entropy, recursion and
distributional consequences are written proofs.
