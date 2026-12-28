# How many exchange partners can fit in a private bracket?

Assume failure of expected linear comparisons and use the
[hard priors](../rivals/HARD_SPLITS.md). Throughout, log is binary. Allow
any preliminary transcript P of expected O(n) comparisons, including
independent coins. Use the [sequential experiment](../entropy/PROBE_REPLAY.md#4-generating-fresh-answers)
with any fixed integer m ≥ 8. It costs (m+O(1))n comparisons.
These claims concern that experiment, not an arbitrary chain.

Write G for the true optimum. For a label x outside the final chain
let D(x) consist of **all** its exchange neighbours at G whose actual
keys lie strictly inside x's reported bracket. Count even comparisons
already known. Set D(x) empty on the chain.

**Upper bound.** Even in hindsight, allow a set S of labels to
hit any x for which S meets D(x). Then

    m E #hits ≤ E |S| log n + 2n + o(n).                         (1)

In particular

    E Σ_x min(1, |D(x)| / log n) ≤ (2n+o(n)) / (m(1−1/e)).       (2)

The cost of specifying S is included in (1). For a uniform sample
of size ⌈n/log n⌉ it is o(n), which gives the constant in (2).

**Lower bound.** For every fixed d, only o(n) labels in expectation
have at most d neighbours even counting just the still uncertified
[mutual edges](MUTUAL_BRACKET.md). Those edges count towards D(x)
at both ends. Thus for any fixed ε > 0 one can choose a fixed
comparison budget so that except for εn labels in expectation

    d < mutual degree ≤ |D(x)| < ε log n

for every fixed d and all sufficiently large n depending on d.
For a single fixed m the bound (2) gives O(1/m) for the fraction
at degree ≥ log n. It does not imply a little-oh fraction for that m.

## Paying only for the sample order

Recall the experiment. Each label in turn reports a consecutive
group of gaps in the current certified chain. Under the conditional
law given public history every report has probability ≤ 2^(−m)
except heavy singleton gaps. Insert a heavy hit into its known gap.
The final chain has expected length o(n). A report determines
all the comparisons in its search. Use the empty initial chain.

An elementary coding observation will be useful twice. Suppose
that with side messages of expected length B we can predict
a particular light report on each of h marked steps. The marked
positions are known to the decoder. At each unmarked step use
the true conditional report law given **public** history only.
At each marked step put mass one on the forecast. The side codes
are prefix-free and may be interleaved as needed. This gives a
subprobability on messages and transcripts conditional on P.
Marginalising over messages can only increase the assigned mass
of the real transcript. Comparison with its true entropy gives

    m E h ≤ B.

A list of at most J predictions with a uniform choice replaces
m by m − log J. We can also give the decoder G at an additional
cost I(G ; T | P) = o(n), where T is the complete report transcript.
Indeed condition the subprobability on P,G and subtract H(T | P,G)
instead of H(T | P). This does not change the public probabilities.

Supply S, its suborder and a hit mask. Cost at most 2n + |S| log n.
Given G and the suborder, assign each loser its last exchangeable
winner in S, each winner its first exchangeable loser in S, if
available. For a hit this proxy is inside the report, since it
is between the witness and the target. Recover its gap by sending
the position of each new chain member among S on insertion as in
[probe replay §2](../entropy/PROBE_REPLAY.md#2-replay-from-a-sample).
Equivalently send the inserted member's actual rank in [1,n] and
use that version if ranks of S are sent instead of the suborder.
For the suborder version, send the count of S strictly before the
inserted label. Given its insertion gap, the count splits a known
span a+b, allowing ties. Send the smaller part and a direction bit.
The inequality

    (1+min(a,b))(1+a+b) ≤ 2(1+a)(1+b)

and concavity give O(q+(q+1) log(1+n/(q+1))) bits on q insertions,
hence o(n) in expectation. No independence of S is used. A hit
cannot coincide with an inserted pivot as a target, and the proxy
cannot be a current pivot because it lies in an open bracket.
This proves (1).

More precisely the suborder can cost H(Π restricted to S | P,G,S)+1
in expectation by conditional prefix coding. The masks may also
use conditional codes. For (2) sample S independently and uniformly
as above and include it in P, ignoring it during the experiment.
This saves the n-bit sample mask in (1).
The miss probability conditional on D(x) is ≤ exp(−|D(x)|/log n).
Use 1−exp(−u) ≥ (1−1/e) min(u,1). This proves (2).

### Keeping a longer tail

In fact for **any fixed** A ≥ 1, choose instead ⌈n/(A log n)⌉
sample labels. If q = E #hits / n, encode the mask at expected
cost at most n H₂(q)+1 by the independent Bernoulli(q) code.
Here H₂ is binary entropy. Thus

    m q ≤ 1/A + H₂(q) + o(1).

The elementary inequality H₂(q) ≤ bq + log(1+2^(−b)) follows
by comparison with the Bernoulli law of odds 2^(−b).
Taking b = m/2 and A = 2^(m/2) gives the stronger truncation

    E Σ_x min(2^(m/2), |D(x)| / log n)
        ≤ (2(1+log e)n + o(n)) / (m(1−1/e)).

This uses log(1+u) ≤ u log e and exactly the same miss estimate
at the new scale. It controls the average contribution from
degrees well above log n. It gives no bound on the untruncated
mean without controlling the exceptional tail.

## A stronger constraint inside each star

Here we do **not** transmit the suborder. For any hindsight S
use the same proxy rule and group hits by their proxy. In time
order intersect the rank intervals of the hits within each group.
They share the proxy rank. Start each intersection at [1,n].
For any fixed positive integer K with K+2 < 2^m, let F count hits
whose reported rank interval

* fails to lie strictly inside the old intersection at both ends, or
* retains at least 1/K of the **old intersection’s** ranks after the update.

Then

    (m − log(K+2)) E F ≤ 7n + o(n).                              (3)

In particular with K = 2^⌊m/2⌋ all but O(n/m) expected hits
strictly nest and reduce the remaining rank count by a factor
greater than K. This holds even for the S maximising F. Ignoring
the exceptional hits, each star can contribute at most log_K n
such reductions for K > 1. Unlike (1), this describes the shape
of the actual reports. It is related to [nested reports](NESTED_REPORTS.md),
where a shared trigger date plays the part of the common rank.

**Proof.** Send S, the hit mask and the F mask in 3n bits. Send
multiplicities of the chosen extrema on S separately for maxima
and minima, using ≤ 4n bits by unary coding. One can include
all targets with nonempty candidate sets. The multiplicities and
G determine the assignment. Any competing selection of maxima
would strictly lower the sum of their actual ranks, which is
fixed by the multiplicities. Reverse for minima.

Send actual ranks on each chain insertion with the same splitting
code, this time counting all labels strictly before the insertion.
Thus on reaching a hit we know the old common rank interval and
the possible report intervals in actual rank coordinates. Each
group of gaps corresponds to the open interval between its two
outer pivots, using sentinels. Different groups have disjoint
rank intervals. A pivot interior to a group can be included in
that interval, which does not affect the argument.

List the reports containing either old endpoint, and all reports
covering at least 1/K of the old ranks. There are at most K+2.
Every F hit is listed since its report meets the old interval.
Apply the list coding observation, updating intersections even
on exceptional hits. This proves (3).

One can tighten the old range further before each prediction.
For instance a winning proxy is cheaper than **every** adjacent
loser. Intersect with the strict upper bounds reported by all
previous adjacent losers, including nonhits. Use lower bounds for
a losing proxy. An already processed proxy can use its own report
too. All such bounds are known given G and the earlier reports,
and the same proof works without any extra bits.

[ProxyBudget.lean](../../LinearMatroid/ProxyBudget.lean) checks the
list size, strict interior and contraction implication, and the
per-star capacity with arbitrary intervening exceptional steps.
The entropy, sampling and asymptotic statements are written proofs.

The missing step is to exploit degrees that diverge arbitrarily
slowly. A nomination cost exponential in the degree does not
become linear merely by staying below log n.

[Price contacts](PRICE_CONTACTS.md) remove the common extremal
partner requirement. An arbitrary hidden matching works if its
exchange arrows admit monotone prices inside the paired brackets.
