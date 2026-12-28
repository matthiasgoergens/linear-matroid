# Finding a small suspension can require adaptive tests

Can we remove the auxiliary solve from [hidden nominations](../certificates/TRANSVERSAL_NOMINATION.md)
by preparing one batch of extrema and then deciding which labels to
suspend? Even when the attainable score is high, this has a sharp
obstruction.

For infinitely many n take a binary matroid presented by two disjoint
bases of n labels each. Use the n fundamental cocircuits of the first
basis as rows. Suspend any set K of labels. Write W(K) for the distinct
minima of the remaining nonempty rows. Consider the score

    |W(K)| − 96 |K|.

There is a family of planted orders with these properties.

* An adaptive algorithm attains score at least 2n/5 in O(n) comparisons
  on every planted order. It suspends at most 5n/8192 labels.
* Choose any fixed family of ordered prefixes of arbitrary subsets,
  from either end, with arbitrary lengths. Compute the reports exactly.
  Choose K from the reports alone, allowing arbitrary decoding.
  Expected score n/8 on each planted order requires worst-case
  expected Ω(n log log n) comparisons to compute the reports.
  This holds even for random families chosen before comparing.
* O(n log log n) comparisons suffice in this model.

The comparison tree computing the reports may be fully adaptive and
share all work. Reports must be correct and their cost measured on
**all** orders. The score requirement applies only on the planted
orders. Even an extra minima batch to find W(K) after K is fixed is
free for the lower bound. We use the [extrema exposure argument](EXTREMA_SHADOW.md)
with a different graph and objective.

The optimum itself is particularly easy here. All second-basis labels
precede the first basis on planted orders. This separates two methods
of choosing K, and gives no lower bound for general optimisation.
The [ticket scan](../certificates/TICKET_COVER.md) can choose later tests adaptively.

## Many possible directions on one matrix

Set k = 64 and t = 1024. A key has d coordinates, each consisting of
a level in [0,k) and a slot in [0,2t). Thus n = (2tk)^d. Index rows
by the same tuples. In direction i a line varies only slot i. Call
the first t slots candidates and the remaining t targets.

Row u contains key u. In **each** direction j where its level can
increase, lift that level by one, keeping the other coordinates fixed.
Include all candidates of the resulting line and the key at the
original slot. These are the ones of a binary matrix A. Increasing
the sum of levels makes A unit upper triangular. Thus [I | A] gives
two bases. The rows also contain their private first-basis labels.

Choose a hidden direction i. Put higher i-levels first, breaking ties
between lines by increasing lexicographic order of the other digits.
Within each line put one chosen candidate first (its blocker), then
all targets, then the remaining candidates, using public slot order
inside the two lists. Move disjoint sets of at most n/8192 keys each
to the very beginning and very end of the key order, in public order.
Call these the early and late sets. Append the first basis in public
order.

## Adaptive recovery

Select and remove from consideration exactly n/8192 keys at either
end by linear selection. Suspend the cheap end. The middle contains
no moved key. For each direction j compare a pair of middle keys
differing only in level j. Such a pair exists by pairing levels
0 with 32, 1 with 33 and so on. Higher level wins exactly for i.
Now also suspend the cheapest middle candidate in every i-line
where available. This costs O(n) comparisons altogether.

Every middle target above i-level zero wins in the row one level
below it at the same slot. Other lifts and the diagonal are at the
lower level. The only possible earlier middle competition is the
blocker, which would have been suspended. The dear end cannot hurt.
There are at least 63n/128 − 2n/8192 such targets and we suspended
at most n/8192 + n/(2t) labels. This gives the claimed score.

For the fixed-report upper bound request all pair comparisons inside
every row. There are O(nd²) requests since t is constant. The
[graph batch bound](../batches/BUCKET_GRAPH.md) gives O(n log(2+d)) expected
comparisons. Maximise the score by exhaustive search for free.

## Why a useful batch must inspect many lines

Draw i uniformly and choose blockers uniformly and independently in
each line. Independently mark each key early with probability p =
1/65536, late with probability p, otherwise ordinary. Use the order
above even when the sizes exceed their caps. The event of both caps
holding has probability at least 3/4 by Markov and a union bound.

Fix all algorithm coins. Say a line is exposed if some report of
length r contains two distinct keys of the line and fewer than r
marked keys **outside** the line at the requested end of the query.
For a cheapest prefix count early keys, for a dearest prefix count
late keys. Only keys in the query count. This definition depends
on marks, not blockers. If unexposed, changing that line's blocker
cannot affect any report. Its ordinary keys are consecutive, their
internal order alone can change, and a potentially sensitive prefix
is already full before reaching them. Thus on an unexposed line K
is independent of the uniform blocker conditional on marks, direction,
coins and all other blockers.

The n/k boundary rows contribute at most n/k distinct minima. Group
the others by the i-line reached by lifting. Each line has 2t such
rows, all containing its blocker. Apart from early keys, they
contribute at most one distinct minimum if the blocker is neither
late nor suspended. Indeed it precedes all lower-level ordinary
keys and every ordinary key in the line. This remains true for an
early blocker, when all these minima are early.

Allow 2t extra minima for each exposed line, each late blocker and
each suspended blocker on an unexposed line. On unexposed lines
the expected number of suspended blockers is at most E|K|/t,
by independence and disjointness. With Z the exposed line count,

    E|W(K)| ≤ n/k + n/(2t) + 2pn + 2 E|K| + 2t E Z.

The same inequality holds with the left side and the K term both
restricted to the cap event (multiply by its indicator). The cap
event does not depend on blocker choices. Expected score n/8 on
each planted order therefore implies

    3n/32 ≤ 134n/8192 + 2t E Z,     E Z ≥ n/(64·2t).

In fact the proof requires only expected **|W(K)| − 2|K| ≥ n/8**.
The restricted version matters since the decoder can spend
arbitrarily much of its suspension budget on unpromised orders.

## One distribution charging all directions

Independently choose a report end uniformly and a subset T of keys
by independent p-coins. Put T first from that end, in uniform random
order, with all other labels outside in fixed order. This distribution
does not depend on the report family or hidden direction.

For each of the d directions inspect every line. If a report from
the chosen end witnesses exposure with T as its outside marks, choose
one witnessing pair using **only** the family and T outside the line.
Keep this edge if exactly that pair of line keys belongs to T. This
last event has probability p²(1−p)^(2t−2). The edge orientation is
readable from the reports, since the earlier of the two from that
end must appear. The expected edge count is at least

    d · E Z · p²(1−p)^(2t−2) / 2 = Ω(nd).

Indeed each end has the correct marginal mark law and the two
exposure probabilities sum to at least that of their union.
No pair belongs to two directions and each key has degree at most d.

Condition on the coins, chosen end and T. Take a bipartite cut
retaining at least half the edges. For a uniform internal order the
entropy of its orientations is at least the sum over right vertices
of log₂((degree+2)/2). To see this, give keys independent uniform
real scores and reveal all left scores. Each right score independently
selects a gap among its neighbours. The mean sum of squared gap
lengths is 2/(degree+2), by the probability that two fresh scores
are consecutive among themselves and the neighbours. Apply the
collision entropy bound and Jensen. Concavity now gives at least
the retained edge count times log₂(1+d/2)/d. Averaging proves
Ω(n log(2+d)) expected binary comparisons, as required.

## Consequence for the sampled transversal

Sample the n rows independently at rate 1/32. Form the transversal
matroid of labels matchable into those sampled rows and find its
minimum basis F. The [hidden nomination inequality](../certificates/TRANSVERSAL_NOMINATION.md)
applied to the adaptive suspension H above gives

    E[|W(F)| − 2|F|] ≥ |W(H)| − 3n/32 − 32|H|
                     ≥ 2n/5 − 3n/32 − 32·5n/8192 > n/8.

Thus even finding F by fixed reports costs Ω(n log log n) in
worst-order expected comparisons, allowing the batch to depend
on the entire row sample. The sample is part of the independent
coins in the proof. This applies to computing the basis set alone,
without an assignment. The sharp upper bound for suspension does
not claim to return this particular F.

## Scope of the checks

[AxisCover.lean](../../LinearMatroid/AxisCover.lean) checks uniqueness
of a pair's direction, the level and triangularity inequalities,
prefix insensitivity, and the local and aggregate arithmetic.
The graph construction, probabilistic exposure and entropy proof
remain mathematical arguments. [The small checker](../../scripts/check_axis_cover.py)
tests varying dimensions and small alphabets, including the adaptive
witness count and the bound for arbitrary suspensions.
