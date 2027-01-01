# The first batch on an arbitrary matroid

[Scalar blocks](../lower-bounds/SCALAR_BLOCKS.md) transfer polynomial startup bounds to binary matroids.

[Hidden affine fibres](../lower-bounds/HIDDEN_FIBRES.md) give a binary startup lower bound and exponents approaching 1/4 over growing fields for sufficiently large fixed a.

[Winner windows](WINNER_WINDOW.md) give an exact batch in a prescribed direction at half rank for O(n + s R(s)) expected comparisons.

How much of an exact solver do we need to predict s decisions out
of n? The [field examples](../lower-bounds/FIELD_BATCH.md) require
polynomial work before the first reliable decision. Here is a
universal upper bound. It needs exact optimisation only through
size **s**, even if the input is much larger.

Let R(s) be the largest optimal Las Vegas comparison cost per label
through size s. Use a strict weight order with public tie breaks.
All unweighted work, including finding subsets of prescribed rank,
is free. Fix an integer a ≥ 2.

**Theorem.** On every n-label matroid, for every 1 ≤ s ≤ n, we can
name s distinct labels and predict their membership bits with at
most s/a expected errors on each input using expected

    O_a(√(ns) + s R(s))                                         (1)

weight comparisons. In fact either **all reports are certified
losers**, or **all reports are proposed winners**, unless we solve
the whole instance in the small-size case. The unweighted matroid
determines which branch we use. The result does not prescribe
the polarity, a distinction for the [winner game](../prediction/STRICT_GAME.md).

The explicit [general rate](FUTURE_TREES.md) gives R(s) = O(L(s)),
where L(s) = H(s) log₂(2H(s)), H(s) = 1 + log* s. In particular
the bound is O_a(√(ns)) whenever s L(s)² ≤ n. At s = 1 the
algorithm is just a short circuit or the minimum of a random sample.
For s up to a small constant times n^(1/3) we can make **every
report correct simultaneously** with probability at least 1−1/a
at the same asymptotic cost, as detailed below.

## Split on a structural question

Put k = ceil(√(ns)), m = 8ak and b = 64a². If m ≥ n, then
n ≤ 256a²s by k² ≤ 4ns. Solve the whole problem as described
below and take any s answers. Otherwise m ≥ bs, since n > 8ak
and ns ≤ k² imply k > 8as.

Look for a set J of size m with nullity at least m/b. We can do
this before making any comparison. A smaller witness with at least
m/b nullity can be padded, since nullity is monotone.

### Dense case. Focus the search by rank

Solve only a price interval in the restriction to J. Keep a current
interval V, with all cheaper labels of J contracted as C. Its
rejection count is known from the sets alone:

    d(V) = |V| − r(C ∪ V) + r(C).

This counts exactly the labels of V rejected by the greedy scan
on J. Initially V = J and d(V) ≥ |V|/b. While |V| ≥ 2bs, split V
by linear median selection into cheaper and dearer halves. In the
second half include the first in the contraction. The two rejection
counts telescope to d(V), so keep a half with rejection fraction at
least 1/b. Both halves have at least bs labels. Repeated halving
costs O(m) comparisons. At termination

    bs ≤ |V| < 2bs,        d(V) ≥ s.

Optimise just this interval minor. Its losers also lose in the
restriction, and hence globally, since adding earlier competitors
preserves a failed greedy test. Report any s of them. We never
computed the earlier winners or sorted the interval boundaries.

**Terminal cost.** On any O_a(s) labels, split by medians down
to cells of size at most s. This needs O_a(1) levels. Solve each
cell after contracting the full union of cheaper cells. These
greedy answers concatenate exactly because each predecessor set
is unchanged. The expected cost is O_a(s + s R(s)). This applies
both to the retained interval and to the small-size case. For
minor-closed classes use their own R throughout.

### Sparse case. Sample only once

Every possible first m labels have fewer than k/(8a) rejections.
Draw k labels uniformly without replacement and select the cheapest
s of the sample in O(k) comparisons. Report all of them as winners.

Fix the order. Let T be the global position of the s-th sampled
label in cheap-first order. The k+1 gaps of unsampled labels are
exchangeable, since uniform subsets correspond bijectively to weak
compositions of n−k into k+1 parts. Hence

    E T = s(n+1)/(k+1),
    Pr[T > m] ≤ s(n+1)/((k+1)(m+1)) ≤ 1/(2a).

The last step follows from s ≤ k, ns ≤ k² and m = 8ak. Each
rejection in the first m is sampled with probability k/n. Thus
the expected number of errors is at most

    k²/(8an) + s Pr[T > m] ≤ s/a.

There is no independence assumption between the two charges.
For simultaneous correctness, use the sharper rejection count
bound s whenever m is at least bs **and** every m-set has nullity
below s. In general we can obtain that sharper bound by changing
the dense test to nullity at least s. In that branch use the
[deterministic low-rank solver](FLAT_SPLIT.md) on the whole
restriction of size at most m and nullity exactly s, first removing
labels until its nullity is s (each removal drops it by at most one).
This costs O(m + s log₂(2+log₂(s+1))) = O_a(√(ns)) in the stated
range. In the remaining branch the probability of even one error
is at most

    sk/n + Pr[T > m] ≤ 2√(s³/n) + 1/(2a) ≤ 1/a

for n ≥ 16a²s³. That inequality also ensures the small-size branch,
if reached, costs O_a(√(ns)).

## A lower bound from the local record

For fixed a ≥ 16 and sufficiently large s, the worst n-label problem
requires Ω(s R(s)) expected comparisons even with either polarity
and expected error allowance s/a. This holds for every n ≥ s.

Take the [local record](../prediction/LOCAL_RECORD.md) at ceiling
t = floor(s/8), with b₀ ≤ t labels and comparison price p satisfying
1/p = Θ(R(t)). Pack independent copies into n labels, filling the
remaining fewer than b₀ positions with loops. Use direct sum and put
the copies in public successive order, so comparisons between copies
reveal nothing new.

Apply the local record inequality separately to each copy, simulating
all other inputs as private coins. If Q reports are made in the
copies, e of them wrong, and c comparisons are made overall, summing
gives

    0.1735 E Q ≤ p E c + 2.001 E e.

Only within-copy comparisons need charging. Even adaptive allocation
of reports gives Q ≥ 7s/8 and E e ≤ s/16, leaving a positive constant
times s for the price term. Finally R(s) ≤ R(t)+O(1) by the same
constant-depth median split, and R(t) ≥ 1/2 for t ≥ 2. This proves
the lower bound. In particular (1) is sharp up to constants when
s R(s)² ≥ n and a ≥ 16. The lower bound uses the earlier written
reduction to the local record.

## The remaining gap

The term √(ns) comes from choosing between processing a whole dense
set and reaching a sparse prefix by sampling. We have no matching
lower bound for this term. Even at s = 1 the [known example here](../lower-bounds/FIELD_REPORTS.md)
forces only Ω(n^(1/6)) for error below 1/8. At s proportional to n,
(1) still pays the full unknown rate. Exposing cheap, reliable
**one-sided** batches or avoiding the terminal exact solve at that
scale would be a further step towards linearity.

[Lean](../../LinearMatroid/FirstBatch.lean) checks greedy rejection
counts, restriction persistence, median branch arithmetic, and the
error bound from the gap and inclusion counts. The tree construction,
sampling symmetry and lower-bound composition are written proofs.
The [check](../../scripts/check_first_batch.py) compares interval
losers with global greedy on binary and Vámos examples and counts
sampling errors exactly on nine parameter settings.
