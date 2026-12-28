# A sample can predict just half the information

Suppose a client wants to classify every label into one of 2^d
intervals against sorted anchors. Each label may use its own cuts.
There is a deterministic simulator costing

    O(n + d L)

comparisons, where L counts the labels having fewer than d actual
exchange neighbours in their own resulting interval. It never learns
the optimum, the neighbours or L as a prerequisite. For example, at
d = ⌈log₂ n⌉ this allows even exact anchor slots in linear comparisons
when L ≤ n/d. This example requires sufficiently populated slots.

The difficulty with [sample replay](PROBE_REPLAY.md) is that a
sample of order n/d misses a constant fraction of the rich rows.
Sending every missed row literally could cost order nd. Instead
we count transcripts by **predicting a subset of their bits**.
A single sample suffices across multiple rounds of feedback.

## Precise statement

Fix a matroid, a preliminary transcript certifying one sorted anchor
chain, and public tie breaks. Skip anchor targets. In each of k ≥ 1
rounds choose all threshold requests from the previous rounds' replies.
Let Q bound their total number. A binary search on a row can be
expanded into all its possible cuts within this round. Charge those
cuts to Q. We may then simulate all the cuts and reveal just the
search path. Use the bracket from all simulated cuts.

For each nonanchor take the tightest open bracket given by its own
requests across all rounds, using infinite endpoints if needed.
Count exchange neighbours at the actual optimal basis strictly in
this bracket. Let L count nonanchors below d, where 1 ≤ d ≤ n.
Put s = ⌈n/d⌉. On **each** order, with free unweighted work, the
additional number of comparisons is

    O(n + k(s+L) log₂(2 + Q/(k(s+L)))).                         (1)

In particular for ≤ 2^b cuts per target per round a sufficient
condition for linear cost is

    k(b + log₂(2d)) ≤ O(d),       L ≤ O(n/d).

The opening claim uses k=1, b=d. The chain need not be random.
The conditional linear bound allows growing k, for example order
d/log d rounds of d cuts per row. Constructing the chain is extra.

## Predicting only some branches

Restrict attention to inputs with L ≤ l. Keep one representative
order per distinct answer transcript, and let N be their number.
Ignore empty classes. Write the client as a binary tree on these
transcripts, suppressing forced steps. Order tests within each round
publicly. At a branch with u leaves going to v leaves the surprise
of taking that branch is log₂(u/v). It totals log₂ N on every path.

An expert, given all previous actual answers, can predict the next
bit or abstain. Start each expert with unit capital. Abstention
changes nothing. A wrong prediction loses everything. A correct
prediction multiplies capital by u/v. Under a uniform random leaf
every expert ends with mean one, by conditioning at each branch.

Suppose each leaf has an expert making no mistakes and predicting
at least half its surprise. The expert can depend on the leaf. The
total final capital at **every** leaf is at least √N. Consequently

    N ≤ (number of experts)².                                  (2)

No independence of answers or of the abstentions is needed. An
expert can use earlier bits it declined to predict. This is why a
sample missing many labels is still useful.

## Building the experts

Take one representative order and its true basis G. Call the L rows
poor and the others rich. Always predict the poor rows directly.
Draw a uniform s-subset S of the n labels. Each rich row has
probability at least 1−exp(−sd/n) > 1/2 of having a neighbour in
its bracket in S. Mark every such row. By linearity, **some** S
covers at least half the path surprise together with the poor rows.
Here the surprise at each test is fixed before drawing S.

For each marked loser choose the latest adjacent winner in S. For
each marked winner choose the earliest adjacent loser in S. All
adjacent winners precede their loser, and all adjacent losers follow
their winner. Thus the chosen proxy stays inside the final bracket
and answers every requested comparison for its target correctly.

An expert is specified by the following data.

* Give G, S, the poor and marked masks, and the multiplicity of each
  proxy for each direction. This costs O(n) bits by stars and bars.
  These counts determine the assignment among eligible neighbours.
  Any change from the actual maxima strictly decreases the sum of
  their true ranks, whereas preserving counts keeps that sum fixed.
  Reverse for minima. Eligibility uses just G and S, without brackets.
* Route marked requests to their proxies and poor requests to the
  targets themselves. Abstain elsewhere. For each round and each
  representative give the cut in its list of requested anchors in
  sorted order. Use the number of entries strictly cheaper than the
  representative. A requested pivot cannot equal the proxy since
  the proxy is strictly inside the bracket. The lists, including
  their lengths, are known **before** any bets in the round, from
  the actual earlier replies. Empty lists need no bits.

With j requests in a list, ⌈log₂(1+j)⌉ bits suffice. There are at
most k(s+l) lists and at most Q entries in total. Concavity bounds
the bits by O(k(s+l) log₂(2 + Q/(k(s+l)))). Pad to a common length.
Any malformed advice or unexpected history can default to abstention.
Equation (2) bounds log₂ N by twice the advice budget.

## Turning the count into comparisons

Enumerate all orders consistent with the preliminary transcript for
free. For each l from 0 to n give its nonempty class total weight
1/(n+1), divided equally among its distinct transcripts. Use the
terminal slot boxes of the [interval simulator](../prices/INTERVAL_CLIENT.md).
The actual transcript has a working box of weight at least
1/((n+1)N) using l=L. There are at most 2n distinct row and answer
pairs **across all rounds**. This proves (1), without giving the
simulator the class or any expert advice. Keep extra comparisons
private from the client.

## A consequence for hypothetical hard inputs

On the [record priors](DECISION_PRICE.md) with diverging rate R,
after any O(n) expected preparation certifying a chain, take
d = ⌊(log₃₆ R)/8⌋ for sufficiently large R. Every such client with
k(b + log₂(2d)) = O(d) costs O(n) in expectation under (1).

Indeed even running the cuts by separate binary searches costs
O(nd). With the resulting brackets apply the two polarity searches
of the [bracket lemma](PROBE_REPLAY.md#1-count-neighbours-inside-a-private-bracket)
at error η = R^(−1/4), for O(nd/η) expected comparisons. The
finite row bound in DECISION_PRICE (2) gives

    E L = O(36^d n (η + d/(ηR))) = o(n/d).

Here one publicly maximises the number of low unverified rows over
bases and suspensions in each polarity as in that lemma. The true
basis with its failed rows suspended witnesses the required count.
Every cheaper competitor is unverified. The extra searches are only
for bounding L. The simulator never runs them.

Thus even a growing number of rounds can be bought at linear cost
on those priors. The weighted row searches in [FLOOD](../general/FLOOD.md)
change later rows' thresholds after individual replies. Expanding
all that feedback into one batch can make Q enormous. This leaves
the general comparison bound unchanged.

## Verification

[Lean](../../LinearMatroid/FractionalReplay.lean) proves the betting
argument on arbitrary finite binary trees, including conservation,
nonnegativity, the leafwise cover bound and (2). For rational
capitals take the smallest over leaves of the largest final capital
as the common threshold. The sampling, advice counting and matroid
application are written proofs.

## Fully adaptive probes with few changes of answer

The same argument works with **no rounds**. Let Q bound the length
of the actual adaptive request stream on the fixed chain. Choose a
public rule for colouring each request before seeing its answer.
For example use the length of the longest strictly decreasing pivot
subsequence ending here as in [sweep replay](SWEEP_REPLAY.md).
For each representative, separate the routed tests by colour.
Within each such stream skip any tests implied by earlier tests
in that stream. Count flips of the remaining answer bit, starting
from false separately for each stream. Write F(S) for the total.
Use every rich row hit by S, and every poor row as before.

There is an exact deterministic simulation costing on each input

    O(n + f log₂(2 + Q/f)),     f = E_S F(S),

with zero extra term at f=0. Expectation is over the analytical
uniform sample only. In particular this gives (1) for a sequence
of pivots of decreasing subsequence length ≤ k, even if each
next pivot depends on every previous reply. In that example each
colour is nondecreasing, hence at most one flip per stream.
The flip criterion also allows arbitrary movement among thresholds
whose answers are the same or already implied.

**Proof.** Stratify by j = ⌊16f⌋ instead of L. For each leaf choose
a sample with at most j flips that still predicts half the surprise.
Indeed the probability of exceeding j flips is at most 1/16 by
Markov (zero if f=0). Expected covered surprise even after setting
it to zero on those samples is at least
(1−1/e−1/16) log₂ N > (log₂ N)/2 for N > 1.

Replace the cut lists by the subset of global request times where
a flip occurs. The expert knows the current representative and colour,
and can recognise implied tests using the previous representative
replies. At every nonimplied routed test toggle the stored bit just
when the time is marked. The bits predicted in this way are correct
on the chosen path. Include forced tests when advancing the clock.
Indexing subsets of size ≤ j costs O(j log₂(2+Q/j)) bits for j>0
and zero at j=0, by the binomial bound (use a bitmap for j ≥ Q/2).
Apply (2) and the same box mixture, now over ≤ 16Q+1 classes.
The log of this class count can be avoided by giving class j mass
1/((j+1)(j+2)), whose description cost fits the displayed bound.

[Lean](../../LinearMatroid/FractionalReplay.lean) also checks exact
reconstruction from flip flags for streams chosen from the previous
answers. The expected flip estimate and the class code are on paper.
