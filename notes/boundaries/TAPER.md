# Keeping packet errors from multiplying

**Update.** [Freezing detected inversions](../packets/PACKET_FREEZE.md) gives
exact expected O(n + e log² n) comparisons for fixed q.

Use the [noisy chain pivot](NOISY_PIVOTS.md) setting. We know a partial
order and a partition into antichains called packets. Layer i contains
packets of size in [2^i,2^(i+1)) and has width at most q 2^(i+1).
In the actual strict order let e be the Hamming distance of the minimum
basis G from the nearest vector F of cheap packet prefixes. Neither e
nor F is given. Put L = max(2,ceil(log₂(n+1))).

**Theorem.** For fixed q and e = O(n/L³), a single such preparation
suffices for exact Las Vegas optimisation with expected

    O(n (1 + log log L))

additional comparisons on each input. This is a **triple logarithm**
in n. It extends the range of errors at the price of a slowly growing
factor. For e = O(n^(1−δ)) the [original algorithm](NOISY_PIVOTS.md)
already gives linear cost. Neither approach supplies the preparation
for an arbitrary matroid.

The key change is to track exceptions still live. When a block correctly
predicts a whole stretch of exceptional bits, those bits leave the minor.
That buys room for a few fresh errors nearby.

## Voting and retirement

Use the same stages, sampled chains, merges and minor updates as in
[the predictor](NOISY_PIVOTS.md#algorithm). Choose integer k ≥ 2,
stride b = max(1+ceil(log₂ q),1+floor(log₂(k²))). At stage j each
participating packet has independent pivot coins of probability p = 2^−j.
After merging we know the position and current minor greedy bit Y of
each pivot. At j = 0 finish exactly. Otherwise do the following.

* In live packet order end a block at every kth pivot, including that
  pivot in the block. Leave the incomplete tail alone. Every block is
  known as a set, even though its internal order need not be known.
* A full block votes only if all k sampled bits agree. In each run of
  consecutive winner votes count from the right, starting at t = 0.
  Retire each such block as winners with probability min(1,2^(t−k)).
  Count loser runs from the left and do the same for losers, except
  suppress the t = 0 loser block entirely.
* Always retire the pivots with their exact Y bits. Contract the retired
  winners and delete the retired losers.

Suppression ensures perfect prefixes stay perfect. The last pivot of
a winner block certifies everything before it in a perfect prefix.
For a loser block use the preceding block's last pivot. With exceptions
the prediction can be wrong and we run [exact repair](../repair/REPAIR.md) at the end.

## Sampling estimates

Condition on the stage history. Fix one participating packet of original
size s and live size m. Write U = k/p. A full block is bad if its length
is outside [U/2,2U] or it votes and more than U/16 labels disagree with
its vote in Y. For absolute c > 0,

    E[sum of (length + U) over bad blocks] = O(s exp(−ck)).       (1)

Indeed after each block start the remaining coins are fresh. Pad beyond
the packet with arbitrary fixed bits and fresh coins. The waiting time W
for k successes has mean U and second moment ≤ 2U² by summing geometric
waiting times. The two length tails are exp(−Ω(k)) by binomial Chernoff
bounds at U/2 and 2U. For either vote, the first floor(U/16)+1 opposing
labels after the start would all have to be missed, of probability at
most exp(−k/16). Cauchy–Schwarz bounds the expected bad charge per
start by O(U exp(−ck)), reducing c if necessary. The expected number
of starts is at most 1+mp/k. Since sp ≥ 1, absorb the extra factor
k into the exponential, again reducing c. This argument also gives
expected incomplete tail length at most U by scanning backwards.

## Paying for errors

Let D count live disagreements of Y with F. Among retired bits let A
count disagreements kept at Y (absorbed), C disagreements changed to F,
and V agreements changed away from F (fresh mistakes). Let H count
disagreements with F in the full provisional answer, including retired
bits. The [one-bit minor sensitivity](NOISY_PIVOTS.md#why-early-mistakes-cannot-cascade-unchecked)
bounds changes on the remaining labels by C+V. Thus

    D' ≤ D − A + V,       H' ≤ H + 2V.

We claim conditionally on the stage history

    2 E[V] ≤ E[A] + O(n exp(−ck)).                              (2)

Fix the pivot coins first. Consider winner votes. Entirely on the
winner side of F, they cause no fresh mistakes. Entirely on the loser
side, a good voting block when retired absorbs at least 7U/16 bits
and creates at most U/16 fresh mistakes. A good voting block straddling
the cut creates at most U/16 fresh mistakes but might absorb nothing.

Pair this last block with the next winner vote immediately to its right
if consecutive and good. If retirement probabilities are w and v, then
w ≤ 2v. Together twice their expected fresh mistakes are at most
2(w+v)U/16 ≤ 6vU/16, covered by the second block alone. No block pays
twice. For loser votes reflect this argument. When the paying neighbour
is the suppressed loser block, the crossing probability is at most
2^(1−k). The same bound applies at any run end. Such unpaid crossings
cost O(s 2^−k) per packet. A bad neighbour instead costs O(U), and
bad blocks themselves cost at most twice their length. Apply (1) and
sum. Exact pivot retirements outside voting blocks can only help.

Consequently the conditional expected increase of H+2D is at most
O(n exp(−ck)). Initially H=D=e. Over at most L stages the prediction
has expected Hamming error against G at most

    4e + O(n L exp(−ck)),

by the triangle inequality. The same potential bounds E[D] at all
intermediate stages. Choose k = Θ(log L) with a sufficiently large
absolute constant so L exp(−ck) ≤ L^−4. Exact repair now costs O(n)
in expectation under the theorem's hypothesis.

## How much stays live?

In a packet with d live dirty bits, mark every full block containing
a sampled dirty bit and the possible block straddling F. The expected
number marked is at most pd+1. Between marks the votes agree with F,
so at most 2k blocks per interval can fail to retire, allowing for a
cut between blocks. Each costs at most 2U labels apart from (1).
Including the tail gives expected remaining size at most

    O(k² d + k²/p + s exp(−ck)).                                (3)

By the [merge accounting](NOISY_PIVOTS.md#why-the-comparison-cost-is-linear-for-fixed-parameters)
we need only sum expected participating live sizes weighted by
1+log(2q)+h, where h=i−j is layer age. For fixed q this is O(1+h).
First participation costs O(nb). At subsequent visits the preceding
age a = h−b gives 1/p ≤ s/2^a in (3) for that preceding stage.
Cap this contribution at s. The ages start in [0,b) and advance by b,
so summing (1+b+a) min(1,k²/2^a) costs O(b) per original label
by 2^b ≥ k². For the other terms use at most L stages each weighted
by O(L), giving in total

    O(nb + L² (k² (e + n/L⁴) + n exp(−ck))) = O(nb).

No packet guarantee on a minor was used.

## Checks and remaining gap

[Lean](../../LinearMatroid/Taper.lean) checks the block inequalities and
potential update, conditional on the indicated counts. The probability,
partition and total cost arguments above are written proofs.
[Python](../../scripts/noisy_pivots.py) accepts the block size as the optional
argument `block`. The [integration check](../../scripts/check_noisy_pivots.py) uses
small blocks to exercise mistakes, checks perfect prefixes and runs
reference repair. The tests do not establish the asymptotic estimates.

A constant block size leaves a constant leakage allowance per stage
in (2). Eliminating that accumulation while retaining rapid retirement
would be a route to a linear bound for this wider error regime.
