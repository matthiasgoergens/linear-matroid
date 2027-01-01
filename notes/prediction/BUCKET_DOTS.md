# Which exchanges can a bucket pay for?

[Local price windows](../repair/WINDOW_CUT.md) give exact repair at a different scale for each label, with a sharp formula for the effect of retiring correct decisions.

The auxiliary [tail vote](TAIL_VOTES.md) works when the cut is small
at most anchor positions. We can subtract the part of the cut that
continues across a whole price bucket. The same picture gives a
different batch of guaranteed votes from the bucket boundaries alone.
These are alternatives. We do not add the votes of the two batches.

Use the notation of the tail vote. Give the m anchor keys their true
cheap-first indices 1,…,m for analysis only. Let N be the coloured
auxiliary matroid. Both colour classes are bases. Write

    R(i,j) = rank in N of the first i red and first j blue copies.

Use the [two flags](../rivals/TWO_FLAGS.md) of red and blue prefixes.
There is a permutation σ with

    R(i,j) = i+j − #{p ≤ i : σ(p) ≤ j}.

Indeed each row marginal starts at one and ends at zero, and drops
once by diminishing returns. Transposing the mixed difference gives
one drop per column too. Draw an arrow from p to σ(p). The directed
cut g(P_i) = R(i,i)−i counts arrows going left across i. Equally it
counts arrows going right across i.

Suppose we know consecutive buckets, with maxima, but no internal
orders. For a bucket (a,b] define

    L(a,b) = R(b,a) − b = #{p > b : σ(p) ≤ a}.

These are leftward arrows going all the way across the bucket.
L is public, even though σ can be hidden. For a key i in this bucket set

    c_i = g(P_{i−1}) − L(a,b).

Thus c_i counts leftward arrows across the preceding cut with at least
one endpoint in the bucket. Refining buckets can only lower it.

## Red first within buckets

For every t ≥ 0 we get certified lower bounds on the two candidate
errors with sum at least

    ceil(m/2) − #{i : c_i > t}

in expected O((t+1)m) comparisons beyond bucketing. This applies to
arbitrarily many buckets and does not require their internal orders.

Initialise auxiliary prefix repair by greedy in bucket order, taking
all red copies before all blue copies within each bucket. Order each
colour arbitrarily. For a true prefix just before i or just after
red i let j be the number of red copies in that prefix. It contains
at least R(b,a)−(b−j) = j+L(a,b) of the initial basis, since among
the chosen copies through the end of the red phase only b−j can be
absent. Its rank is at most j+g(P_{i−1}) by the unit marginal.
So both deficits are at most c_i. Run t updates in the true order.
The [exceptional-key argument](TAIL_VOTES.md#why-a-few-rounds-suffice-when-few-cuts-are-high)
now applies verbatim. Only c_i > t can pay for a damaged red target
or a blue-only key. The algorithm need never evaluate c_i.

## Blue first within buckets

Instead take all blue copies first in each bucket. The resulting
number of red copies is exactly

    j = Σ over buckets (a,b] of R(b,b)−R(a,b)
      = #{p : σ(p) lies in a strictly later bucket than p}.

We get j unit probes against known boundaries. This identifies the
size of an explicit batch from ranks alone. It does not claim
maximality among all possible tests.

Take any witnessing split X = R₀ ⊔ J with red basis R₀ ∪ F and blue
basis Z ∪ J ∪ H in the original matroid. For each x in J take the
last bucket touched by F on its red fundamental circuit and choose
any such circuit member z there. This exists because X is independent.
No anchor through that bucket can replace x in the blue basis.
Otherwise moving x to red would witness an auxiliary exchange of
red z for a strictly earlier blue copy, contradicting greedy. In
particular the bucket cannot be last since Y ∪ Z spans.

Compare x to that bucket maximum. A cheaper reply wins the forward
test, since the other blue basis elements span all earlier anchors.
A dearer reply loses the other test, since the whole red circuit
except x is available. As in [reserve splitting](RESERVE_SPLIT.md)
these counts charge the two errors separately. The same tests work
with anchors first and last respectively within every bucket. Thus
the [bucket gap](BUCKET_PROBES.md) is at least j. With Z empty the
colour symmetry makes σ an involution and the
[reverse tie bound](RESERVE_BUCKETS.md#reverse-the-tie-choice)
also gives gap at most 2j.

## No bucket or scale advice

Consider successive balanced median splits. At depth s let c_i(s)
use the bucket containing i. For each i define its hidden cost

    w_i = min over s ≥ 0 of max(s,c_i(s)).

For any m > 4k the duel costs expected O(m(1+w)), where w is the
smallest integer with at most ceil(m/2)−2k−1 keys of cost above w.
Indeed try budgets 1,2,4,…, each time learning that many levels by
linear selection and doing that many repair rounds. Stop when either
error bound exceeds k. At budget at least w the sum exceeds 2k by
monotonicity. At singleton depth the red-first initial basis is exact,
so we may also stop there. The cost sums geometrically.

## Why the subtraction matters

Take m = 12k with k ≥ 2. Use complementary bases in a direct sum
of a rank-2k uniform block and 5k rank-two uniform blocks, each on
twice its rank. Place k anchors of the large block first, all small
blocks consecutively in the middle, and the remaining k large-block
anchors last. The auxiliary matroid of a uniform summand is uniform
on the two copies, so within that subsequence the dots reverse the
indices.

The middle 10k keys have preceding cut at least k, yet at most one
after subtraction using those three buckets. Thus one update suffices
with only 2k possible exceptions. The boundary batch gives just k
votes and any single cut gives at most k+1. This separates these
bounds on the same input. The example itself is easy by direct sums.

Intervals of intermediate length can still contain many crossing
arrows at every key while few arrows cross between buckets. Nothing
here proves an absolute bound on the quantile.

[BucketDots.lean](../../LinearMatroid/BucketDots.lean) checks the
rank and exceptional-key arithmetic. The permutation representation
and the two algorithmic reductions are written proofs.
[Finite checks](../../scripts/check_bucket_dots.py) use 797 small
rank-table pairs and all 2,579 consecutive bucket partitions across
them. They check 3,056 red-first forecasts and 4,952 boundary probes.
