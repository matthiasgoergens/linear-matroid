# Exact matroid optimisation for independent nonidentical weights

[Adaptive product requests](../batches/ADAPTIVE_PRODUCT.md) allow
independent nonidentical keys shared across many successive scans.

[Half-wise independent groups](HALF_GROUPS.md) allow unbounded group
sizes with a universal linear comparison constant.

**Update.** [Hidden mixtures](ANCHOR_INFORMATION.md) extend this result
to KL divergence from arbitrary mixtures of independent key models,
including a bound for adversarial moves.

**Theorem.** Fix any n-element matroid and any independent atomless
real key laws, one per label. There is a deterministic comparison
tree returning the minimum basis on **every** strict order, with
expected O(n) comparisons under those laws. The constant is universal.
The tree may depend on the laws. We assume free structural computation
and make no claim about efficient compilation or total time.

This upgrades [one-batch prediction](../prediction/PRODUCT_GRID.md) to exact recovery.
We never ask for a numerical key or compare to an external constant.
In particular the intervals in the offline design do not have to be
recognisable from a weight. We implement their boundaries approximately
using actual labels, then use only the certified order of those labels
to make irrevocable decisions.

There are two difficulties. Some distributions can be so concentrated
that no other label is a useful proxy for a quantile. We handle those
by sorting small groups. More subtly, the surviving labels in the
next minor can have highly dependent weights. We fix all keys except
one **in the original input**, then count how many different earlier
histories that one key could have caused.

[Crossing brackets](../structure/BRACKET_LOSS.md) relates undecided labels to
true thresholds and to minors consisting of two disjoint bases.

## 1. Certifying decisions with intervals

Start with all labels active. Maintain the minor contracting winners
and deleting losers already certified. In one stage give each active
key an open bracket between two actual keys or sentinels, or keep it
as a point. All points and bracket boundaries belong to one known
sorted chain. The bracket contains the actual key. A boundary need
not be active.

Let l_i and r_i denote the earliest and latest possible positions in
a bracket. Use distinct formal slots immediately after the lower
boundary and immediately before the upper boundary, breaking ties
by ID. These slots lie inside the bracket, beyond all real interior
keys on their respective sides. For a point use its position twice.
Write L and R for the two orders using all left or all right positions.

Let Y_i(v,t) be the greedy bit when i is at t and all others are
placed according to v. Define

    best_i  = Y_i(R,l_i),       worst_i = Y_i(L,r_i).

The real bit lies between these by predecessor inclusion. Fix all
equalities and carry the other labels into the next stage. These
fixings are sound on every input. Greedy in the remaining minor gives
the remaining answer since the true optimum respects all fixings.

**Count the undecided labels by moving one key at a time.** Their
number is exactly

    Σ_i [Y_i(R,l_i) − Y_i(R,r_i)] + Σ_i [Y_i(L,l_i) − Y_i(L,r_i)].   (1)

The two extra terms cancel because greedy always takes the same
rank. Each difference is zero or one. A point can be undecided but
contributes zero on the right. This is why we can keep a permanent
sorted list without having to solve it separately.

For fixed placements of all other keys, either difference can be
one on at most **one gap of a sorted list of boundaries**. The first
position at which the others span i is fixed. Once i loses, it loses
at every later position. This includes the case of a spanning key at
a boundary, which cannot split an open gap.

## 2. Make a sparse chain at scale m

Use integers m ≥ 16 and set

    d = 2^(−m),      M = d^(−10),      q = d^(−4).

This step uses the original n labels, including previously decided
ones. All choices of witness sets are made in advance.

Sweep the line, ending an elementary interval as soon as M distinct
laws each have mass ≥ d in it. If no finite endpoint works leave
one final interval. Number the intervals 1 through a+1, with a
completed intervals. By continuity fewer than M laws have mass
**strictly greater** than d in any interval, including the last.
Also a ≤ n/(Md).

Select q distinct witnesses of mass ≥ d for each completed interval,
with no witness reused in the stage. Indeed any b completed intervals
have at least bMd different eligible labels, as each serves at most
1/d intervals. Apply Hall with q copies per interval. At most
aq ≤ nd⁵ labels serve. This sparsity lets us charge every witness as
exceptional for this stage, even if it is active.

For each interval choose one candidate anchor from its witnesses.
Let μ and ν be the expected counts below its two endpoints. Use
the order statistic of index ceil((μ+ν)/2), starting at one.
The gap ν−μ is at least qd. Each endpoint count has variance at
most q/4, so the candidate misses the interval with probability at
most p = 2/(qd²) = 2d² by Chebyshev. The bad events are independent
across intervals. Sorting the witness sets costs O(mnd⁵).

Read candidates in interval order. If the stack is empty or its
top is smaller, push. Otherwise **discard both** the top and the
incoming candidate, without retrying. The stack stays sorted. Keep
each surviving candidate's interval index, plus sentinel indices
0 and a+1 with values minus and plus infinity.

For any specified completed index, the probability of being discarded
or outside its interval is O(d²). Indeed a cancelling pair encloses
only complete cancelled pairs. Its inclusive index interval has
length 2h and contains at least h bad candidates, since two good
ones cannot cancel. For each h at most 2h such intervals contain the
specified index. The union bound is

    p + Σ_{h≥1} 2h · 4^h p^h = O(d²).

We need this estimate for individual indices, never simultaneous
success on the whole line.

## 3. Give active labels brackets or exact positions

All active points from earlier stages stay points. Active surviving
anchors become points too. For every other label i, the following
short index list can be prepared before any comparisons.

* Call an elementary interval heavy for i if its mass exceeds d.
  For each heavy h mark h−1, h and h+1 within the index range.
  Always mark the two sentinels.
* Group each run of light elementary intervals consecutively,
  closing a group upon reaching mass d or the end of the run.
  Mark the index of the last interval of every group.

There are at most 8/d marks. There are at most 1/d heavy intervals,
at most 1/d full light groups and at most one short group per run.
Use binary search among the **surviving** marked anchors to find
the gap containing i. This costs O(m), even if most marks vanished.

For a gap with consecutive original indices k,k+1, promote i to
a point if either elementary interval k or k+1 is heavy for i,
ignoring index zero. Sort the promoted labels within each such
gap. They number at most 2M per gap, irrespective of anchor errors.
Consecutive indices guarantee that no surviving anchor intervenes.
Merge the resulting chain, including surviving anchors, with the
old active point chain, identifying duplicate IDs. All promoted
labels that remain active stay points permanently. Other labels
keep their open brackets. Apply (1). Retain just the new minor and
the sorted order of its active points. In particular forget the
internal transcripts of witness sorting and merging.

If s labels entered this stage, it costs O(m(s+nd⁵)) comparisons.
The gap sorts cost O(m) per promoted key and the chain merge is linear.

**Good marks.** For any fixed i, with probability 1−O(d) all of its
nonsentinel marks survived in their intended intervals, by the union
bound. On that event every possible nonpoint gap for i has mass at
most 4d under its own law. To see this, its endpoint indices are
successive marks. A heavy endpoint forces consecutive indices and
promotion, and a heavy interior index would itself be marked. Among
light intervals the gap covers at most the starting interval and
one further light group, since every group end is marked. This also
works for the final unanchored interval and the two sentinels.
In the degenerate case with no completed interval a heavy hit is
sorted between the sentinels.

## 4. How much can earlier stages reveal about one key?

Use stages j = 1,2,... with m_j = 16 · 1024^(j−1). Stop before the
first stage with m_j ≥ log₂ n and sort the remaining active labels.
Empty inputs need no comparisons. Write m = m_j for a stage we run.

Fix i and freeze every original key except i. We count the states
entering stage j in which i is still active and has never been a
point. Other states give zero contribution from i to (1). We count
only the data retained by the algorithm, irrespective of how many
different raw comparison traces yield it.

In a past stage l < j the incoming state is fixed in this count.
Varying i can affect at most one candidate, by disjointness of the
witness sets. If i is not that candidate there are at most two
other possible IDs for it, the adjacent order statistics of the
other witnesses. If i is the candidate it must have been cancelled,
since a surviving i would be a permanent point or already decided.

In this last case record whether i was discarded on arrival or
pushed. If pushed, record the number t of comparisons it participates
in as stack top through cancellation. All succeed until the last
one fails. This information reconstructs the entire resulting
anchor chain with i absent, given the frozen keys. In particular
we need no record of the comparisons used to select i.

Set b = floor(m/(8j)). Exclude labels that in any past stage made
more than 2^b such top comparisons. On **each input** at most
jn/2^b labels are excluded, by counting all stack comparisons.
No probability assumption on long histories is needed.

After the anchor chain is fixed, only i's own gap needs recording.
There are at most 8/d_l choices, where d_l = 2^(−m_l). Since i is
never a point, the point merge is independent of its key. All
certifications and the resulting minor are determined by these
data. Thus at most 2^(40m_l+b) continuations suffice per past
stage, a deliberately loose bound. In total there are at most

    2^(40 Σ_{l<j} m_l + jb) ≤ 2^(m/4)

possible entering states, since Σ_{l<j} m_l ≤ m/1023.

## 5. Charge the current ambiguity under the original law

Pay separately for long histories, current witnesses and failed
marks. For any remaining i the current anchor chain depends only
on the frozen keys. For each of the counted entering states, **all
other current placements** in L and R are fixed when i is a nonpoint.
In particular promotions do not depend on how crowded a gap is.
If i becomes a point its contribution is zero.

For each of the two differences in (1) at most one nonpoint gap can
contribute. Its mass is at most 4d when the marks are good. Take the
union over all entering states, without conditioning the law of i on
any of them. By independence the conditional law given only the other
original keys is still its design law. This gives at most 8d·2^(m/4)
expected charge per label on these histories.

Consequently the expected number of labels leaving stage j undecided
is at most

    O(n (j 2^(−floor(m/(8j))) + d⁵ + d + 2^(−3m/4))).          (2)

The first stage costs O(n). Charge each next stage, including the
final sort, at most O(m_{j+1}) per surviving label. Multiplying (2)
by 1024m and summing over j costs O(n), since m grows geometrically
and even m/j grows at least geometrically. The fresh witness bills
sum to O(n) as well. This proves the theorem.

## Scope

[Lean](../../LinearMatroid/ProductExact.lean) proves the endpoint sandwich,
the rank cancellation identity given equal completion sizes, and the
history exponent arithmetic. [The rounding file](../../LinearMatroid/ProductGrid.lean)
proves uniqueness of the crossing for ordered disjoint ranges.
[Finite checks](../../scripts/check_product_exact.py) exercise stack cancellations,
the mark rules and the ambiguity identity on small binary matroids.
The algorithm, probabilistic estimates and full complexity theorem
are written mathematical proofs. The very large scale jumps are for
the proof. This is a comparison result.

The input laws need not have densities. For independent weights with
ties, take lexicographic keys (weight, ID, independent continuous
jitter) with jitter last. Their order is unchanged. Map this key
space to the line by the CDF of the equally weighted mixture of the
jittered laws, using the within-atom fraction at a tied weight and
ID. Equivalently spread each atom of the mixture on (weight, ID)
over its own quantile interval. The mixture becomes uniform, each
component is atomless, and the original order is preserved almost
surely. The algorithm still uses only actual comparisons with ID
tie-breaking.

The worst-input conjecture remains open. This proof uses independence
to control disjoint witness sets and to bound the probability that
one key hits a union of possible gaps.
