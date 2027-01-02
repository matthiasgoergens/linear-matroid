# A small random suborder must predict a long adaptive transcript

[Unordered pairs](PROBE_DICTIONARY.md) recover adaptive transcripts up to sublinear entropy, even with a linear number of spurious pairs and no per-target cap.

[Fractional replay](FRACTIONAL_REPLAY.md) gives a deterministic
per-input simulation bound for many rounds on one fixed chain.

[Blind replay](BLIND_REPLAY.md) removes the basis from the decoder on
a near-record sequence, even for a vanishing sample fraction.

Suppose expected linear comparisons fail for arbitrary matroids.
Take the [record priors](../rivals/HARD_SPLITS.md), writing Π for the strict
order on n labels and G for the minimum basis. All entropies below
are in bits. Allow **any** preliminary transcript P of expected
O(n) comparisons, including its independent coins.

On this same sequence all of the following hold.

* **Fixed batch.** Given P, choose a sorted chain certified by P
  and O(n) comparisons of labels with chain members. The joint
  conditional entropy of their answers given P is o(n). This holds
  for every fixed number of such batches, even with new certified
  chains and arbitrary adaptation between batches.
* **Sequential probes.** Start a chain empty or certified by P.
  Compare targets to current chain members, inserting targets into
  the chain when their gaps become certified. Allow arbitrary
  adaptation and at most a fixed b comparisons per target. Write T
  for the answers. For an independent uniform sample S of size
  floor(pn), for **any fixed p > 0** up to one,

      H(T | P,G,S,Π restricted to S) = o(n).                      (1)

  Choices are deterministic given the public history. Include any
  independent probe tape in P. Each comparison is charged to the
  target, with no limit on uses of a chain member as pivot.
* **There is a lot to predict.** For any fixed positive integer m
  there is such a sequential experiment with b = m+O(1) and

      H(T | P,G) ≥ mn − o(n).                                   (2)

  For two uniformly chosen disjoint samples A,B of fixed positive
  densities independent of the input, the mutual information of
  their suborders given P,G,A,B is therefore **ω(n)**. The same
  holds without G. Even after the preliminary comparisons, the
  two samples share arbitrarily many bits per original label.
  This is a statement about the average over the choice of samples.

The full suborders can be very expensive to obtain. No algorithm
gets them as free advice. The point of (1) is that even the answers
to *actual cheap probes* must be redundantly encoded. In particular,
a counterexample cannot rely solely on the kind of long-range
dependence in the [random list example](PILOT_ORDERS.md), invisible
to short experiments. The basis in (1) is decoder side information.
One cannot simply drop it from that equation.

## 1. Count neighbours inside a private bracket

Use the following consequence of [decision pricing](DECISION_PRICE.md#uniformly-over-all-candidate-bases).
After any O(n) expected comparisons, remove at most ηn vertices
and count vertices of degree at most d in the remaining unverified
exchange graph at G. In expectation even the best hindsight removal
leaves at most

    70 · 36^d ηn + o(n)                                         (3)

such vertices, for fixed d and η. Also any certified chain has
expected size o(n), by [chain sandwich](CHAIN_SANDWICH.md):
for any fixed D spend 3Dn more comparisons and certify the answers
on that chain except for ≤ 3n/D labels. Certified decisions are
o(n) by the same record bound. Then let D grow.

**Bracket lemma.** After any such experiment with a certified chain,
assign each nonchain label x any public lower and upper boundaries
L(x),U(x) from that chain or sentinels with L(x) < x < U(x).
For each fixed d, only o(n) labels in expectation have at most d
actual exchange neighbours **strictly inside their own bracket**.
We need only the lower boundary for losers and upper for winners.
One may ignore edges already certified by the experiment.

Here is the upgrade from graph degree to an interval statement.
Work on losers, with the unverified graph at the actual G. Let X
be the low-count losers. At a winner y make the list of the L(x)
of its neighbours in X, sorted by the public chain, retaining ties.
Skip the entries strictly below y. Across all y the sum of skips
is ≤ d n, since each skipped incidence has L(x) < y < x.
The first remaining entry, if any, is a single forecast per winner.
A sentinel below the chain is always skipped. Equality causes no
problem since the winner can itself be a boundary.

Send G, X and the skip counts in unary. These O((d+1)n) bits
determine the lists and forecasts without sending any identities
of the skipped edges. Use [chain probes](../prices/CHAIN_PROBE.md) on this
whole menu in O((d+1)n/η) comparisons. Except at ≤ ηn winning
rows the forecast comparison is certified. For chain winners it
is free. On all other successful rows we now know y ≤ L(x) < x
for every nonskipped entry. Delete the failed rows. Every member
of X now has unverified degree ≤ d. By (3), take n to infinity
first, then η to zero. Reverse the order and use the dual for
winners. The record estimate already allows either polarity.

This is a deterministic second pass with a simultaneous guarantee
over all the hidden lists. It replaces the second information
charge in [cut covers](CUT_COVER.md) when only low degrees matter.

## 2. Replay from a sample

Take the final chain of the sequential experiment. For each target
outside it, use the tightest two bounds among the comparisons asked
of that target, retaining sentinels if necessary. These bounds are
in the final chain even if the target was processed early.

From G and the suborder on S compute a substitute for each label:

* for a loser take its latest exchangeable winner in S,
* for a winner take its earliest exchangeable loser in S.

Declare an exception if the label is a final chain member or no
substitute is strictly inside its bracket. If a bracket contains
more than d neighbours, the chance of missing all is at most
(1−floor(pn)/n)^d, since the experiment ignores S. Any hit puts
the appropriate extremum inside as well. Apply the bracket lemma
for each fixed d, then take d to infinity. There are o(n) expected
exceptions. Their mask and b answer bits each cost o(n) expected
bits by the subset entropy bound and concavity.

The decoder also needs to locate each chain member in the sample
order as it is inserted. Its identity and insertion gap are known
from replay, since all final chain members use their real replies.
Insert initial chain members in their known order. Keep the counts
of sample labels strictly before the inserted members, in sorted
order, with sentinels 0 and |S|. A new count splits a span a+b
into a,b. Describe the smaller part with a direction bit and a
self-delimiting integer. Since

    (1+min(a,b))(1+a+b) ≤ 2(1+a)(1+b),

the total cost for q insertions is
O(q + (q+1) log₂(1+|S|/(q+1))) by telescoping the sum of log
spans and applying concavity. This is o(n) in expectation since
E q = o(n). Membership in S handles equality with a pivot.

Each ordinary reply can now use the substitute against the current
pivot. No requested boundary separates it from the actual target.
Thus the next query, including the time and identity of every
insertion, is recovered inductively. This proves (1).

## 3. Fixed requests need no sampled order

First cap each target at b requests. Conditional on P the lists
are fixed. Sample as before. We can even dispense with Π on S.

Given G and S the eligible substitute sets are known. Send only
the multiplicities of the chosen substitutes over S, separately
for maxima and minima. Empty candidate sets are known. These counts
force the complete assignment. Indeed any other feasible assignment
with the same counts ties the total true rank of the maxima, but
each change strictly decreases it. Likewise for minima. This is
the [extrema code](HALF_GROUPS.md). Stars and bars gives cost
O(pn log₂(2/p) + log n).

Route **all** fixed requests to their substitutes when defined.
For a substitute receiving j requests its answers are determined
by one cut in the sorted list of the requested pivots, allowing
equality by using a three-way position. The lists are known before
decoding any replies. Sum log₂(2j+1) over substitutes, with rounding.
For at most Cn requests this costs O(pn log₂(2+C/p) + log n) bits.
Use the same exception mask and patches as before. Thus the answer
vector T has

    H(T | P,G) ≤ O(pn log₂(2+C/p)) + o(n).

Take p to zero after the limit in n. [Hard splits](../rivals/HARD_SPLITS.md)
gives I(T ; G | P) ≤ I(P,T ; G) = o(n), proving the assertion
without G. If a target has j > b requests, send its real cut at
cost O(log₂(2+j)). Summed over those targets this is
O(Cn log₂(2+b)/b). Drop them from the bounded calculation and
then take b to infinity. This also works with an expected request
bound by concavity. A fixed number of rounds follows by appending
each completed batch to P and using the chain rule.

## 4. Generating fresh answers

Process every label once in ID order starting with the empty chain.
At each step compute the posterior distribution of its gap given
the public history including P. Isolate atoms heavier than 2^(−m)
as singletons. Pack each remaining run greedily in consecutive
groups of mass at most 2^(−m), including zero-mass gaps. Adjacent
groups have combined mass greater than this bound, so binary search
on the chain identifies the report in at most m+O(1) comparisons.
Insert every heavy singleton hit into its certified gap. Nothing
else need be inserted. Use arbitrary designs on null histories.

The answers are equivalent to the reports. At all but o(n) expected
steps the realised report is light, since heavy hits form a certified
chain. Each light report contributes at least m bits of conditional
surprise. This proves (2) after subtracting I(T ; G | P) = o(n).
Unlike the geometric pilot of CUT_COVER, the procedure has no
frozen batch, no crowded labels and no stopping-time estimate.

Finally condition on P,G,A,B. By (1) the transcript can be
recovered up to o(n) bits from either suborder. The inequality

    I(X ; Y) ≥ H(T) − H(T | X) − H(T | Y)

under this conditioning proves the mutual information claim by
(2), since m is arbitrary. Removing G costs at most n bits.
In particular one can choose m arbitrarily large even **after**
any fixed number of earlier sequential experiments.

## 5. Even the unordered set of queries must carry the information

For sequential probes with direct gap insertions, let W specify **any** graph
of at most Cn pairs containing all the actual queries. It may be
chosen in hindsight. It need not give directions, the time order
of the probes, or the chain. Then

    H(T | P,G,W) = o(n),      H(T | P) ≤ H(W | P) + o(n).         (3a)

In particular, when W is the actual unordered set of queried
pairs, H(T | P,W) = o(n) since W is a function of P,T.
Thus in (2) even the choice of the pairs, ignoring all their
answers and all timing, must have at least mn−o(n) bits of
conditional entropy. The second inequality of (3a) follows from
the first by dropping W after bounding H(T | P,G) and using the
record information estimate. For arbitrary W we do not assume
conditional independence of T and G given W.

**Proof.** Send the final chain mask. This costs o(n) bits on
average. To get its order, keep the certified initial chain order
and send the indegree vector of the true orientation of the graph
induced by W on final chain labels. For q such labels the counts
sum to at most Cn and cost O(q log₂(2+Cn/q) + log n) bits by
stars and bars, hence o(n) in expectation. The orientation is
unique, since the edges where two such orientations differ would
be balanced and, if nonempty, would contain a directed cycle.
The initial chain and these comparisons certify the final chain
order by insertion. Here insertions must be certified by the
probes against the current chain and its order, as in Section 4.
Only this direct rule is needed here.

Use the sample code of Section 3. Route to each substitute the
**entire list** of possible comparisons in W of its target
against final chain pivots, ignoring other pairs. These lists
are now known and have total size at most 2Cn. Their answers
for the substitutes still cost O(pn log₂(2+C/p) + log n) bits.
The substitutes need agree only on the comparisons actually
requested. Patches send at most b replies per exceptional target.
Replay the algorithm one comparison at a time. For a hindsight W
choose S independently of all data including W. The bound follows
by letting p decrease to zero as before, or fixing it first and
then taking the infimum of the limiting upper bounds.

**Partial coverage.** For the experiment of Section 4, even a menu
chosen from P of at most 2^(an) graphs with at most Cn pairs each
covers the actual run with probability **o(1) for a < m**. Send
the first covering index on success. The same proof gives a patch
code of expected length o(n) weighted by the success indicator,
since all its charges can be bounded unconditionally. Choose the
independent sample size fraction tending to zero sufficiently
slowly by diagonalisation, or include a fixed positive margin
between a and m and then take p to zero.

Outside probability o(1), successful encodings therefore use at
most an+o(n) bits, by Markov. Also the chain has size o(n) with
high probability, so the surprise of the realised T given P is
at least mn−o(n) by Section 4. The same holds given P,G outside
another event of probability o(1). Indeed the log probability
ratio log₂(Pr[T|P,G]/Pr[T|P]) has mean o(n) and its negative
tail at depth t is bounded by 2^(−t), so its expected positive
part is o(n). For each fixed P,G,S the short encodings describe
at most 2^(an+o(n)) transcripts, each of typical probability at
most 2^(−mn+o(n)) since S is independent. Summing proves the
claim. This is a conditional obstruction for the specified probe
experiment on a hypothetical hard sequence. It is no lower bound
for arbitrary optimisation algorithms.

## Verification and open step

[ProbeReplay.lean](../../LinearMatroid/ProbeReplay.lean) checks the
skip-count budget and first safe boundary and proves adaptive
substitution for interval clients in final chain coordinates.
The menu argument uses [ChainProbe.lean](../../LinearMatroid/ChainProbe.lean).
The coding, posterior and limit arguments remain written proofs.

The gap is adaptivity across targets. For fixed requests we send
one cut per substitute. In the sequential experiment later requests
can zoom into the very interval identified by earlier replies.
A sample of arbitrarily small fixed density can still have enough
order entropy to supply those replies. We have not ruled out this
behaviour simultaneously for all cheap experiments.

[Mutual brackets](../prices/MUTUAL_BRACKET.md) require both endpoints to fit
and allow a public span test on the edge set.

[Adaptive sweeps](SWEEP_REPLAY.md) also have sublinear answer entropy
when pivots move in a bounded number of monotone streams.

[Proxy budgets](../prices/PROXY_BUDGET.md) go in the reverse direction.
High report entropy limits how many targets any small sample can
hit, and forces successive hits sharing a proxy to nest.
