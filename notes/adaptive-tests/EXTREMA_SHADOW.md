# One fixed batch of set extrema can cost sorting

[Hidden blockers on coordinate lines](AXIS_COVER.md) separate
adaptive suspension from choosing the suspension using one fixed
batch of extrema. On a binary family the costs are O(n) and
Θ(n log log n) comparisons respectively.

**Update.** [Unordered selections](../lower-bounds/SELECTION_BARRIER.md) require
quadratic total quota in one batch. Whether requesting them forces a
sorting cost in comparisons remains a different question.

Can we replace the sorting step in [threshold
testing](../prediction/THRESHOLD_LIST.md) by an arbitrarily large family of set
maxima, all chosen in advance? Even sharing every comparison across
the family, this strategy has a sharp worst-case obstruction.

**Theorem.** On binary matroids given as two disjoint bases, the
following model requires Ω(n log n) worst-input expected comparisons
to output a rank-sized prediction missing at most n/96 winners in
expectation on every strict order.

* Before seeing any comparisons, choose any finite family of reports
  using the matroid and private coins. A report gives the first k
  members of a specified subset **in order**, reading either cheapest
  or dearest first. Each report can have its own k. We also allow
  just a specified function of the identity of a single extremum,
  such as the Boolean test “is x cheapest in this set?”.
* Compute the requested reports exactly. The comparison tree may be
  fully adaptive, randomised and shared across all the reports.
* Decode using only the reports and the coins. Only the final
  prediction may err.

Sorting suffices. In particular, even a fixed list of proposed bases
with every individual fundamental-circuit verification flag available
to the decoder is subject to the lower bound. A flag asks whether
the outsider is dearest in its circuit. A comparison of two set
minima on disjoint sets is another permitted Boolean report.

The [quadratic pair-probe bound](SHIFT_PAIRS.md) alone would give
little here. A single set maximum can encode the result of many
different potential comparisons. We prove that a useful family of
reports must sometimes reveal a dense graph of comparisons **all
at once**.

## Measuring exposure on paired inputs

Use the [binary translation construction](SHIFT_PAIRS.md#a-hidden-translation)
with n = 12r. It has 2r left and 2r right targets. For each shift
d, greedy takes all the early auxiliary labels and the cheaper member
of every consecutive pair

    L(i,c), R(i+d,c).

The remaining auxiliary labels are late. The r shifts give 2r²
distinct possible pairs, called addresses. The order of the blocks
of two targets is arbitrary. Independently place each block in an
early, middle or late bucket with probabilities 1/4, 1/2, 1/4.
Order blocks by bucket, breaking ties by left index. Orient each
pair by a fresh fair bit.

Fix the algorithm coins. An address is exposed if for its shift
flipping its bit changes some report. For an ordered prefix this
requires both endpoints in the query and fewer than k other queried
labels preceding the block in the requested direction. These conditions
also suffice. For a function of one extremum, use k = 1 and require
that the two endpoints give different values of the function.
Exposure is independent of all the orientation bits.

For an unexposed pair, the decoder on the two orientations gives
the same subset. The expected symmetric difference on that pair is
one, even if it chooses both or neither. The total symmetric difference
is twice the number of misses. Average over the r shifts and restore
the coins. Since n/96 = r/8, the sum of the unexposed probabilities
over the 2r² addresses is at most r²/4. Thus the sum of probabilities
of being both middle and exposed is at least 3r²/4. We will only
need r²/2.

## A different input exposes many comparisons simultaneously

Independently choose a direction uniformly and retain each target
with probability 1/8 to obtain T. Put T first in that direction,
ahead of **all** other labels, including the auxiliaries. Use a
uniform order inside T and a fixed order outside. This is a valid
weight assignment to the very same matroid. It need not satisfy
the paired input promise.

Form a bipartite graph on T before choosing its internal order.
Include an address if some report in the chosen direction contains
both endpoints and fewer than k *other* members of T. For a function
of an extremum impose the same distinction of values as above.
Every such edge can be oriented from the reports. Its earlier endpoint
must appear in the prefix, even if the other endpoint is omitted.
For the functional report the extremum must be one of the two.

**Why is the graph dense?** Fix one address and condition on its
block being middle in the paired experiment. Fix one report direction.
For every other block, couple its bucket and the two independent
retention coins so that whenever at least one label is retained, the
block precedes the middle bucket in that direction. This is possible
because

    1 − (7/8)² = 15/64 ≤ 1/4.

Use independent couplings across blocks. Give the two distinguished endpoints independent
retention coins as well. Both are retained with probability 1/64. Conditional on this event every other retained
target was a predecessor in the paired experiment. Therefore **any**
witnessing report of this direction still works. This inclusion for
the whole family is important when there are exponentially many
reports. The coupling may be chosen separately to prove each edge
probability, since the marginal law of T is always the same.

Averaging over the direction costs at most a factor two by the union
bound. Thus each edge probability is at least 1/128 of the probability
of middle exposure (we even discarded the factor from conditioning
on the middle bucket). The expected edge count is at least r²/256.

## Entropy of a dense bipartite comparison graph

Condition on the family, direction and T. Generate the order of T
by independent uniform real scores in [0,1]. Even given the exact
left scores, the edge orientations contain at least

    ∑ over right vertices v of log₂((degree(v)+2)/2)

bits of conditional entropy, averaged over those scores. Indeed
the orientations at different right vertices are conditionally
independent. At degree d the right score identifies one of the d+1
gaps between the sorted neighbour scores, including the end gaps.
The probabilities are the gap lengths. Shannon entropy is at least
minus the log of their sum of squares. Jensen permits averaging that
sum before taking minus log. Its mean is 2/(d+2), since two independent
extra scores land in the same gap precisely when they are consecutive
among the d+2 scores.

Each degree is at most 2r. By concavity the sum is at least

    (edge count)/(2r) · log₂(1+r).

The orientations are determined by the reports and the graph.
For each fixed random tape, binary comparison transcripts at leaves
are prefix-free, so their expected length bounds this entropy from
above. Averaging gives at least r log₂(1+r)/512 comparisons. The
distribution used for this cost bound does not depend on the tape.
This proves the claimed worst-input bound.

## What survives

The argument uses accuracy on the paired orders and the cost of
computing exact reports on other orders. It gives no sorting lower
bound under the paired promise alone. In fact a report can include
auxiliary labels that suppress it on unwanted shifts. For each
address of shift d, ask for the maximum of the two targets together
with the selectors that would be early under d. For the true shift
the maximum is the dearer target. For a wrong shift at least one
selector is late, so the answer is determined by the shift alone.
On the promise, identify the shift with O(log n) comparisons as in
[the pair-probe algorithm](SHIFT_PAIRS.md#the-cost-of-one-batch),
then compare the 2r actual pairs. These fixed reports suffice to
decode every choice, since exactly the true shift reports targets.

The lower bound also does
not apply to adaptively chosen report families, unrestricted use of
the internal comparison trace, or general unordered top-k sets.
For the latter, thinning the blockers could put both endpoints into
the reported set and hide their relative order.

The [Lean file](../../LinearMatroid/ExtremaShadow.lean) checks adjacent
exposure for ordered prefixes, transfer to a new order with fewer
blockers, the two-dice coupling and the final density arithmetic.
The fair-bit loss uses [the earlier flip lemma](../../LinearMatroid/ShiftPairs.lean).
The distributional and entropy arguments are written proofs.
[Small exact tests](../../scripts/check_extrema_shadow.py) enumerate block orders,
subsets and prefix decodings for random report families. They use
one direction, where retention 1/4 and predecessor probability 1/2
also work.

[Local closure rules](SHIFT_HEIGHT.md#even-computing-a-certificate-costs-sorting-in-the-local-model)
give a version of the sorting lower bound for arbitrary implications
within each directed star.

[Independent switches](SHIFT_ADVICE.md) give a lower bound of
Ω(n log(n/(a+1))) additional comparisons after a bits of advice,
even allowing local closure certificates in the same batch.
