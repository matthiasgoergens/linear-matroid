# Linear lists of approximate bases

[One random anchor](ANCHOR_BALLOT.md) gives bounded-error prediction in O(L(k+1)) comparisons and exact Las Vegas recovery in expected O(n + L(k+1) + Pk), with P the general repair rate.

Suppose a list of L ≥ 1 bases of an n-element matroid contains a
basis missing at most k winners. We need no indication which one.

**Theorem.** In expected

    O(n + L (k+1) log(k+2))

weight comparisons we can return a listed basis missing at most 9k
winners. The cost holds on every order even if the promise fails.
All unweighted computation is free. At fixed k a list of O(n)
predictions therefore suffices for exact expected linear optimisation
under the promise, by [repair](../repair/REPAIR.md). This extends the
[exact-list result](RARE_SCALE.md) to balls of fixed radius.

The key is to share the expensive first step of the
[randomised duel](DUEL_RACE.md) across many pairs. The pairs can
disagree on entirely different subsets of the ground set.

## One batch of disjoint pairs of candidates

Fix h = 3k+1, b = h log₂(k+2) and a real scale a ≥ 1.
For m pairs at distance greater than 2k, one trial costs in expectation

    O(n/a + m a b).

It certifies elimination of one endpoint of each pair except for a
failure probability at most 1/4 **per pair**. Failures may be correlated.
Here disjoint means no candidate is paired twice. Labels may be shared
arbitrarily.

Set q = ceil(16ah). Work in each pair's reduced matroid on its
symmetric difference, contracting the common part as in the
[deterministic duel](DUEL_SAMPLE.md). If some set of at most 2q+h
labels has nullity above 2k, trim it to nullity 2k+1 and find its
losers. This costs O(q log(k+2)) by merging greedy lists in the
reversed dual of that restriction. If this case does not apply and
the symmetric difference has fewer than q labels, its rank equals
its nullity and is at most 2k. Solve it directly by the same merge
bound and discard an endpoint at distance above k from its optimum.

For every remaining pair call its cheapest q labels its front.
These fronts are unknown.

* Sample each ground label independently with probability 1/a.
  Put each sampled label into one of 4h buckets independently and
  uniformly. Use the **same sample and buckets** throughout the batch.
* For every pair and bucket ask for the cheapest sampled label of
  that symmetric difference in that bucket, skipping empty sets.
  With s sampled labels and at most 4hm queries, the
  [set minima theorem](../../THEORY.md#verification-and-sampling) costs
  O(s + hm) expected comparisons. Average over s.
* For each pair take the 2h−1 cheapest distinct answers, failing
  if too few. One side H supplies h of them. Take any such h as S
  and find their maximum w. This costs O(h) by selection.
* Starting with the opposite basis B as U, compare **distinct**
  useful rows with w, removing each more expensive row from U.
  Use the [useful row lemma](DUEL_SAMPLE.md#otherwise-there-are-many-useful-rows)
  with t = 2q. While the gain is at most k, more than 2q choices
  are useful, so we can always find an unqueried one for q+k
  attempts. Each removal adds one to the gain. At gain k+1 discard
  B by the [prefix certificate](../../LinearMatroid/DuelRace.lean).
  If we exhaust the attempts without success, report failure.

If at least 2h−1 buckets receive a front label then w is in the
front. At most q−1 rows precede it, so q+k distinct attempts suffice.
To bound the probability, reveal the sampling and bucket choices
on the front in order. Until we hit 2h−1 buckets each label hits a
new bucket with probability at least 1/(2a). The expected number of
draws needed in an indefinitely continued experiment is at most
2a(2h−1). By Markov the chance the first q fall short is at most 1/4.

## A tournament that does not accumulate error

In round i starting at zero take a maximal matching of active centres
at distance greater than 2k. All unmatched centres are within 2k of
one another. Save one of them, if any, as a finalist and retire all
unmatched centres. If there are no pairs, finish this phase.

Use scale a = (5/4)^i. Repeat the batch from scratch until at least
half the pairs succeed. The expected number of failures per trial is
at most m/4. By Markov the acceptance probability is at least 1/2.
Fresh trials therefore cost at most twice the one-trial expectation,
even if a trial's cost and success are correlated.

Keep the survivor of each success and **both** endpoints on failure.
There are at most 3m/2 active centres left, hence at most 3/4 of
the previous number. The expected round cost is bounded by a constant
times

    n (4/5)^i + L b (15/16)^i.

Both series sum geometrically. If a good centre exists it cannot
be eliminated in a successful duel. When it retires, the saved
representative is within 3k of the optimum. We have O(log(L+1))
finalists, at least one that good.

Now duel finalists **sequentially** at radius 3k whenever their
distance exceeds 6k. Once none remain that far apart, return any
survivor. The triangle inequality gives 9k. No error allowance was
spent on earlier rounds where a candidate won or failed a duel.

For completeness, apply the batch bound with m = 1, scale
max(1,√(n/b)), and fresh retries until success. Replacing k by 3k
changes b by a constant factor. Each final duel thus costs
O(√(nb) + b) in expectation. Since log(L+1) = O(√L) and
2√(nbL) ≤ n + bL, this final phase fits the same total budget.

## What a hard distribution would have to avoid

Under the [posterior reduction](POSTERIOR.md), suppose V > n/192.
If a union of L radius-k balls with L b = O(n) has constant mass,
and (k+1) log(n+2) (1+log log(n+2))² = O(n), run this tournament
then exact repair. Truncate the combined experiment at twice its
uniform expected bound on covered inputs. On each such input it
finishes with probability at least half. Exact leaves earn at least
V²/n in squared movement as in the exact-list argument. Fixing the
coins gives a positive learning rate. Thus on a sequence of hard
priors the mass of every such union must tend to zero.

This says nothing yet about finding a list covering arbitrary orders.
In particular the weights can induce far more than linearly many
widely separated optima.

[DuelBatch.lean](../../LinearMatroid/DuelBatch.lean) checks the deterministic
round accounting, retry incidence inequality, bucket count and error
arithmetic. The sampling and matching arguments, set minima invocation
and tournament as a whole are written proofs.
