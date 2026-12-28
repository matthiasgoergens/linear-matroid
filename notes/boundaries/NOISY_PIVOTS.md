# Chain pivots with hidden exceptions

**Update.** [Freezing detected inversions](../packets/PACKET_FREEZE.md) gives
exact expected O(n + e log² n) comparisons for fixed q.

A [chain pivot](CHAIN_PIVOTS.md) can certify a whole part of an
antichain when its winners form a prefix. What if only approximately
true, on the actual order alone?

**Theorem.** Let P be a known partial order respected by the weights,
with ties broken by label. Partition its n labels into antichains
called packets. Layer i consists of packets of size in [2^i, 2^(i+1)).
Require just that P on each layer has width at most q 2^(i+1), q ≥ 1.
Let e be the minimum number of membership bits one must change in the
true minimum basis G to make the winners a cheap prefix in each packet.
This distance and the locations of the exceptions are unknown.

For each positive integer b there is a predictor with

    expected comparisons    O(n (b + log(2q)))
    expected Hamming error  ≤ (1 + 5^floor(log₂(n)/b)) e.

Both guarantees hold for every fixed input with n ≥ 1. Only weight
comparisons are charged. The predictor can return a dependent set of
the wrong size. With fresh coins, [exact repair](../repair/SQUARE_REPAIR.md) always
recovers the optimum for expected additional cost

    O(n + n^(log₂(5)/b) e log n (1 + log log n))

for n ≥ 2, with small cases treated directly. In particular for fixed
q and **e = O(n^(1−δ)) for any fixed δ > 0**, choose b > log₂(5)/δ.
This gives exact expected linear comparisons. A single preparation
on the original ground set suffices. We need no promise on its minors.
For random preparation use the bounds conditionally before averaging.

## How to supply packets

For example give each label one of q colours. Greedily remove largest
monochromatic antichains as in the deterministic algorithm. The width
bound follows because at the start of layer i each colour has width
less than 2^(i+1). This step is independent of all correctness promises.

One sufficient promise is that after ignoring some t labels, no
same-colour incomparable pair has the earlier label losing and the
later winning. Then e ≤ t, by extending each remaining packet prefix
through the ignored positions. It is enough that this hold within the
extracted packets. No information about the ignored set is used.
For example, a small vertex cover of those offending pairs in the
actual order suffices. With a single colour and no prior comparisons
this includes a uniform quota with a few hidden loops. With several
layers even the prefix lengths need not be related.

The exact [signature theorem](CHAIN_PIVOTS.md) handles equality of
frontier increments. Here we allow violations, and we only ask about
one order. Constructing suitable packets cheaply in general is open.

## Algorithm

Fix a chain partition of each layer meeting the width bound. Neither
packets nor chains change, except for skipping retired labels. Maintain
the current minor by contracting guessed winners and deleting guessed
losers. This makes sense even for inconsistent guesses.

First increase b to at least 1 + ceil(log₂ q), which preserves the
claimed cost and can only decrease the error bound. Take j in
decreasing steps of b, from the largest multiple of b at most
the highest occupied layer index through zero. At stage j do the following.

1. In each layer i ≥ j, sample each chain independently with probability
   p = 2^(−j), using fresh coins. Use all its live labels as pivots.
   Pivots within **one packet** are independent Bernoulli samples
   because an antichain meets each chain at most once. Correlations
   between packets do not matter.
2. Sort the pivots by merging chains. Locate them against every live
   chain, including layers i < j, using the asymmetric merges below.
   Each pivot now knows its full cheaper set on the live ground set,
   so its exact greedy bit in the current minor is free.
3. In each participating packet, fit a prefix to the sampled bits with
   the fewest disagreements. Ties are arbitrary. Predict winners up
   to the last sampled label in the fitted prefix and losers from the
   next sampled label onwards. Retire these two parts, using the exact
   minor bits on sampled labels themselves. Leave the open gap live.
   A missing boundary means the corresponding retired part is empty.
   In particular, an unsampled packet stays live.

At j = 0 we have the whole live order, so the last step simply finishes
the current minor exactly.

## Why fitting the sample works

Fix the stage history, a live packet, its current greedy bits Y, and
**any** comparison prefix F in that packet. Call disagreements between
Y and F dirty, all other labels clean. Let d count the dirty labels.
We bound the number of fresh mistakes, meaning retired **clean** labels
assigned the opposite bit.

Consider overshooting the right end of F. Condition on the sample
coins for all dirty labels. Let D count sampled dirty labels to the
right of F. Compared with the cut at F, every clean sample included
to its right costs one, and only dirty samples there can compensate.
So at most D clean samples lie in the overshoot. With D = 0 there
is no overshoot because its last label would itself have to be sampled.

For D > 0 the number of clean labels passed is at most the waiting
time for D+1 successes on the clean labels to the right, padding the
sequence by fresh independent coins if necessary. This has conditional
expectation (D+1)/p ≤ 2D/p. Averaging the dirty coins gives at most
twice the number of dirty labels on that side. Reverse and complement
for undershooting on the left. Thus the expected number of fresh
mistakes is **at most 2d**. This proof even permits following the fit
on the pivots themselves. Keeping their exact bits can only help.

## Why early mistakes cannot cascade unchecked

Fix once and for all a vector F of packet prefixes at distance e from G.
Consider the full provisional vector consisting of already retired guesses
and the current minor's greedy optimum on all live labels. Let D be its
Hamming distance to F. Initially D = e. Even as labels retire, F on
each remaining packet is still a prefix.

Suppose we retire a set R in this stage, correcting u disagreements
with F and introducing v fresh ones there. The remaining optimum
changes in at most u+v positions. Indeed fixing R at its current greedy
bits preserves every other decision. Flipping one fixing from deletion
to contraction can only lose winners by diminishing returns and reduces
the remaining rank by at most one. The reverse flip is symmetric. This
argument does not require the contracted labels to be independent.

The new distance is consequently at most

    D − u + v + (u + v) = D + 2v.

Conditionally, E[v] ≤ 2D by summing the fitting bound over packets.
Thus each nonfinal stage multiplies expected distance by at most five.
The final exact stage preserves D. There are at most floor(log₂(n)/b)
nonfinal stages. Adding e by the triangle inequality proves the theorem's
prediction bound.

## Why the comparison cost is linear for fixed parameters

Let mᵢ be the original layer sizes. At stage j write lᵢ for the number
still live before sampling, tᵢ for the number of pivots there and t for
their total. For a participating layer put h = i−j. We first prove

    ∑ over stages and i ≥ j of (1 + log(2q) + h) E[lᵢ]
      = O(n (b + log(2q))).                                      (1)

On first participation h < b. On subsequent visits put a = h−b ≥ 0.
In the preceding stage the sample probability was p' = 2^(−j−b).
In one packet of original size s the remaining size is at most the
longest gap in that sample on the then-live labels. For gap length at
least z the probability is at most

    min(1, (1+s p') exp(−p' z)).

The gap either starts at the beginning or just after a sampled label.
This union bound holds conditionally on the earlier history. Summing
the tail, splitting at ceil(ln(1+s p')/p'), gives expected length
O((1+ln(1+s p'))/p'). Since 2^a ≤ s p' < 2^(a+1), the expected
remaining fraction is O((1+a)/2^a). Summing this bound times
1 + log(2q) + b + a proves (1) by geometric decay.

**Ordering pivots.** Within a layer merge the sampled chains in balanced
rounds. Conditional on a particular live label being sampled, the
expected number of sampled chains there is at most 1 + q 2^(h+1).
Concavity of log gives expected cost O(1 + log(2q) + h) per sampled
label. Merge the resulting lists from highest layer down, adding one
at a time. A pivot from layer i pays for at most h+1 such merges.
Both costs are covered by (1).

**Locating pivots.** Remove pivots from each chain before merging
against the pivot list. Recall the [asymmetric merge](CHAIN_PIVOTS.md):
thin one list of length v by stride 2^a and merge against length u
in at most v/2^a + (1+a)u comparisons. Put Q = 2^ceil(log₂ q).

* For i ≥ j thin the pivot list by 2Q 4^h. With at most q 2^(i+1)
  chains this costs at most 2^j t / 2^h plus
  O((1+log(2q)+h) lᵢ) across that layer.
* For i < j put d = j−i. If 2^d < 2Q thin the pivots by 2Q.
  This costs at most 2^j t / 2^d plus O(log(2q) mᵢ).
  Otherwise thin the layer chains by 2^d. This costs at most
  mᵢ/2^d + (1+d) 2q 2^(j−d) t.

Each lower layer is near (2^d < 2Q) in at most one stage, since
b ≥ log₂(2Q). Its other mᵢ/2^d charges sum geometrically. The terms
involving t sum to O((1+log(2q)) 2^j t) per stage, using

    ∑ over d ≥ log₂(2Q) of (1+d) 2q / 2^d = O(1+log(2q)).

Conditionally, E[2^j t] is precisely the participating live size.
Thus (1) covers these terms as well. All packet-local operations after
the merges use the already learned pivot positions.

## Checks

* [Predictor](../../scripts/noisy_pivots.py) uses only the comparison oracle to learn
  order information. It accepts arbitrary colours, including wrong ones.
* [Packet check](../../scripts/check_packet_fit.py) enumerates every binary word and
  sample through length ten, including adversarial tie breaking. It
  checks the 3d bound on all retired errors against Y (at most 2d fresh
  and d dirty), even when extrapolating through the sample itself.
* [Integration check](../../scripts/check_noisy_pivots.py) verifies every pivot's
  cheaper set, the minor changes, the potential inequality and final
  [reference repair](../../scripts/check_repair.py) on binary, Vámos and multiscale
  examples. The reference repair uses sorted scans to check correctness,
  so only the predictor has a comparison counter here.
* [Lean](../../LinearMatroid/NoisyPacket.lean) checks the waiting-time recurrence,
  arithmetic of the cutoff bound, one-label sensitivity for matroid ranks,
  transfer inequality and growth over finite histories. The probabilistic
  coupling, comparison accounting and full algorithm are written proofs.

There is no general construction here of packets with sufficiently few
hidden exceptions. In particular the amplification estimate does not
give a constant-factor approximation to e with a fixed stride for all n.
