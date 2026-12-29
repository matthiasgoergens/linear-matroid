# Count the expensive insertions as a subsequence

[A hidden exchange cover](SWING_COVER.md) gives exact linear comparisons
with arbitrarily many exceptions inducing only linearly many edges,
under a stronger decay condition on the remaining labels.

[Unsorted packet thresholds](../packets/PACKET_THRESHOLD.md) test all extreme
rules against a sparse sample in expected linear comparisons and
give nearby pointers under inverse logarithmic switch decay.

Let P be any comparison transcript on an n-label matroid, n ≥ 1,
and fix a strict true order extending P. Structural search is free.
Write σ(W) for the maximum size of a [simultaneous switch](../lower-bounds/SWING.md)
contained in W, tested in the **original full problem**, allowing
zero. Put H(n) = 1+log* n and L(n) = ceil(H(n) log₂²(2H(n))).

**One-transcript theorem.** Let G be any g labels in their true order,
q = n−g. For dyadic t ≤ g split this list into t-blocks, clipping the
last one. Suppose for fixed A, ε > 0,

    Σ_blocks W σ(W) ≤ A g / (1+log₂ t)^(1+ε).                 (1)

Then the exact minimum basis takes **O_{A,ε}(n + q L(n))** expected
additional comparisons. One Las Vegas algorithm handles all choices
simultaneously, knowing neither G nor any parameters. Contrast the
[power decay condition](SWING_BUDGET.md) with t^δ in the denominator.
Only scales t = 2^(2^i) and t = 1 will be needed.

**General preparation target.** On each minor it suffices to spend
expected linear comparisons to leave a hidden G with E g ≥ ρn
satisfying (1), for any fixed ρ > 0. This remains open.

## Count just one band

Run the [random budget algorithm](SWING_BUDGET.md) with price one on
any working set U of m labels, in a fresh uniform arrival order.
Keep the rules of P frozen. On failure of the membership tests, c is
the ceiling of log₂(1+f), where f is the gap distance to the nearest
failed threshold or end. Draw independent budgets K in advance, one
per label, with Pr[K ≥ i] = 1/(1+i) through the largest possible c.
Admit precisely when K ≥ c. This costs expected O(1) per arrival.

For dyadic k ≥ 1 consider arrivals in the band k < c ≤ 2k. Take any
fixed W inside a true interval of at most 2^k labels. There are at most

    O(sqrt(k |W ∩ U| σ(W)))                                  (2)

expected arrivals of this band in W, **including those set aside**.
Also one may always use the trivial |W ∩ U|.

To prove it, first count admissions. Condition on the labels of W ∩ U
with K ≥ k, say b labels. Their relative order remains uniform.
Every admitted band label is among them. At its arrival there is
**no rule naming it on any subset of itself and the earlier admissions
of this band in W**. Otherwise the threshold of that rule would be
within 2^k−1 gaps (at most that many other labels in the interval).
The tightest failed threshold is at least as close, contradicting
c > k. A singleton rule would already have settled it.

This property is hereditary under taking subsequences. On a fixed
r-element support at most s^r orders have the property, s = σ(W).
Indeed at most s labels can be last. Those without a rule naming them
on any subset of the support are themselves switchable, by the
[extremal rule lemma](SWING_INSERT.md#two-tests-against-a-sorted-list).
Remove the last label and repeat. Hence for the number X admitted,

    Pr[X ≥ r | sampled labels] ≤ binom(b,r) s^r / r!
                               ≤ (9bs/r²)^r.

We used r! ≥ (r/3)^r. This bound allows arbitrary dependence on
everything else that happened. In particular we never condition on
the set actually admitted. Above 6 sqrt(bs) the tail is at most
4^(−r), so E[X | sampled labels] = O(sqrt(bs)), also when bs = 0.
Average over b using E b ≤ |W ∩ U|/(1+k). Finally an arrival's band
is determined **before its own budget is read**, so it is admitted
with probability at least 1/(1+2k) conditional on being in the band.
This last step is unconditional on the sampled set. It proves (2).

## A bound without a power law

For each k choose any partition of G into sets W of true span at
most 2^k, counting all intervening ground labels. Define

    F_k = Σ_W min(|W|, sqrt(k |W| σ(W))).

Use k = 1,2,4,... strictly below ceil(log₂(1+n)). Different partitions
are allowed at different scales. We prove the exact bound

    O(n + q L(n) + Σ_k L(k) F_k).                             (3)

In particular the algorithm need not learn any partition. Overlaps
would also work by assigning each covered label to one set.

For (1), take k ≥ 2 and t = 2^(k/2). If t ≤ g use the indicated
t-blocks in G. Otherwise use all G as one block. Blocks of full span
greater than 2^k contain at most nt/2^k good labels in total, since
their spans are disjoint. Split those into singletons. When t ≤ g,
Cauchy–Schwarz bounds the other contribution by

    sqrt(k g Σ σ(W)) ≤ O_{A,ε}(n k^(−ε/2)).

When t > g simply use F_k ≤ g < n / 2^(k/2), since n ≥ 2^k
for every band considered.
Thus the dyadic sum in (3) is linear since L(k) grows more slowly
than every positive power of k. Empty G is immediate.

## Produce a bracket group at any chosen scale

For a dyadic cutoff h ≥ 1 call a failed arrival far when c > h.
Write R_h = Σ_{k≥h} F_k, including only the bands above. On U run
the process for a uniform J in 0 through T−1, T = ceil(m/32), m > 0.
The expected cost of this stage is O(m). To analyse the stop,
imagine continuing for T steps. The expected number of far arrivals
is at most q + O(R_h), by (2) applied to the whole imagined run.
At a prefix call an unprocessed label live if its membership tests
would fail against the current anchors. Apply those same tests to all
unprocessed labels at the stop. The expected number of far live
labels there is at most 32 times the far-arrival bound. Indeed the
next label is uniform among at most m unprocessed labels and m/T ≤ 32.

There can also be crowded gaps. With B = 4096(1+h), let z be the
number of live labels in a gap. The potential Σ max(0,z−B) starts
at most m and never increases, even on a skipped arrival. Inserting
an anchor can only remove other live labels and split one gap.
In a gap with z ≥ 4B at least half its labels are central, with B
others on each side. An admitted central arrival drops potential by
at least B. A central arrival that is not far is admitted with
probability at least 1/(1+h). Thus the expected number of arrivals
live in crowded gaps over the T steps is at most

    2((1+h)m/B + E[number of far arrivals]).

Here centrality is measured before reading the next budget. The factor
two uses uniformity of the next label, even if all central labels
happen to be far. Average over the stopping point as before.

Keep all admitted anchors as singleton slots. Each live label with
c ≤ h gets a public bracket from a successful interval test of
radius b = 2^h−1 around a finger. This costs O(1) comparisons per
label without computing c. Choose a maximum subset of these brackets
with overlap at most D = 1 + 4B(4b+1), counting the anchors too.
Every label from an uncrowded gap with such a bracket would fit,
since its true gap lies within 2b of every covered slot.
All successful membership tests give irrevocable global decisions.
Pass everything else to the next stage, including skipped pilot
arrivals. Their number is at most J < m/32. Consequently

    E[m_next | U] ≤ m/4 + O(q + R_h).                          (4)

Indeed the crowd term proportional to m is at most 64m/4096.
The algorithm uses none of the true gap counts.

## Pay the high rate only on later groups

Use stages j = 0,1,... with price w = 2^j. Stop at the first stage
with w ≥ L(n), making the remaining labels one group with empty chain
and universal brackets. Otherwise use the smallest dyadic h with
L(h) > w in the preceding construction. Cap h at the first dyadic
power at least n if needed. Then L(h) = O(w) and L(D) = O(w).
The cutoff is nondecreasing. Only implement radii up to the chain
length. The last stage needs no preparation. Empty stages cost zero.

Write m_j for the volume entering stage j. Multiply (4) by 2w and
sum. Half of Σ_j 2^j E m_j is absorbed on the left. The q terms
sum to O(q L(n)). For a fixed band k, the stages charging F_k have
w < L(k), so their weights sum to at most 2L(k). This gives

    Σ_j 2^j E m_j ≤ O(n + q L(n) + Σ_k L(k) F_k).

Fix all certified decisions. Merge the anchor chains from last to
first in O(Σ m_j) comparisons. A merged slot projects onto one slot
per group. Thus through stage j the overlap is at most (j+1) times
the largest group bound so far, giving rate O(2^j) by [expiry](EXPIRY.md).
At the last stage just use [FLOOD](../general/FLOOD.md). As in the
[carry argument](CHAIN_TIERS.md#charging-only-for-lists-that-survive),
solve remaining labels through stage j with later ones first deleted
and then contracted. Agreeing decisions are certain and the rank
difference leaves at most the later volume as carry. Thus at most
2m_j labels enter either solve. This proves (3).

## A positive fraction is enough on every minor

For partial progress we can dispense with brackets entirely.
Run [random budgets](SWING_BUDGET.md) on the full permutation with a
fixed price λ, admitting with probability λ/(λ+c). The proof of (2)
now gives O(sqrt(k |W| σ(W)/λ)) for k ≥ λ. For c ≤ h the chance
of omission is at most h/λ. For k ≥ h and k < λ, the same argument
gives O(sqrt(|W| σ(W))), also bounded by O(F_k) after summing and
using the trivial bound. Choose h so the tail Σ_{k≥h} F_k is small
enough, then λ large compared to h/ρ. Expected good omissions are
at most ρn/4. Apply the [chain sandwich](../entropy/CHAIN_SANDWICH.md) as in
[SWING_BUDGET](SWING_BUDGET.md#two-ways-to-finish) to certify at least
ρn/2 labels in expectation. Recursing proves the reduction.

## Formal scope

[SwingBands.lean](../../LinearMatroid/SwingBands.lean) checks the support
count, backwards order bound, factorial tail inequality and weighted
stage absorption. It uses the [fixed mass lemma](../../LinearMatroid/SwingBudget.lean).
The sample argument, bracket construction and overall algorithm are
written proofs.

[Small binary checks](../../scripts/check_swing_insert.py) enumerate orders on every
support and verify the s^r bound. They also check the interval exclusion
at each far state and the potential at admission and omission branches.
Only six far states arise on these tiny inputs, all in the first band.
These checks do not test the large-scale asymptotics or group solver.
