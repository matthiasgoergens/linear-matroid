# Hiding exchanges from whole set-minimum queries

**Update.** [Individual padding labels](HIDDEN_EXTREMA.md) extend
the lower bound to adaptive tests, with a sharp logarithmic query cost.

[Adaptive partner lists](../trees/ADAPTIVE_PACKING.md) let a tester propose
individual pairs after seeing comparisons. Here a single query
can check a centre against **every** label in a set. We can even
ask for several adaptive rounds. We also give a binary example
showing why testing one fixed extremum is insufficient.

## A simultaneous prediction theorem

Fix any prior on strict orders P of n ≥ 1 labels. A test has k rounds,
each asking for the minima or maxima of at most d arbitrary nonempty
sets. Sets may overlap and a round can depend on the previous answers.
The report is the entire transcript of this test. The test has no
other access to the order. Assume k,d ≥ 1.

**Theorem.** For any integer m ≥ 1 a randomised learner can produce
a strict order L using

    O(k n log₂(2 + md/n))

expected comparisons. For **every** fixed test the probability
over P and the learner that its reports on P and L differ is at most

    ε = (n−1)/(m+1).

The same learner works simultaneously in the sense of one probability
bound per test. The test designer may know the prior and learner. The
designer cannot see the learner's coins or choose the test after
seeing P. L need not belong to the support of the prior.

For a [posterior coupling](../trees/ADAPTIVE_PACKING.md#the-experiment) let T
record all learner coins and observed comparisons, and draw Q from
the posterior given T independently of P. For every fixed test

    Pr[reports on P and Q differ] ≤ 2ε.                        (1)

Indeed L is determined by T and both orders have the same conditional
law. Use the two failures against L. We can start with a common
preparation, applying the theorem in each posterior. Then tests can
also be functions of that preparation.

## The proof uses just n−1 edges

Against a known distribution on tests, sample m tests independently
and run them on P. In each round run all current requests together
using two [set extrema calls](../../THEORY.md#verification-and-sampling).
This gives the cost bound. For the prediction keep just the reports,
discarding internal traces.

Each reported minimum implies edges from that minimum to all the
other members of its set. Reverse these for maxima. Every extension
of these edges gives the same reports, also for adaptive tests by
induction on rounds. Put a vertex at the length of a longest incoming
path, giving sources height zero. Sort by these integer heights,
breaking ties by label, to get L. This takes no weight comparisons.

Now do the same construction on m+1 tests. At each nonsource
keep just one incoming edge from height one less and mark one
test supplying it. At most n−1 tests are marked. Removing an
unmarked test leaves **all heights unchanged**. They cannot increase,
and the kept paths still witness every height. Consequently the order
predicted from the other m tests answers the omitted test correctly.
For a uniformly random omission the failure probability is at most
ε. Exchangeability gives the same bound for a fresh test after m
independent training tests. This works for each fixed input when the
sampling distribution is fixed independently of the input.

Finite minimax now gives one learner against every test for the
specified prior. The learner actions are lists of m tests, with the
same prediction rule and batch implementation. The opponent actions
are the finitely many test trees. Randomising a fresh test is also
allowed. The learner's comparison bound holds on each input, but
the prediction guarantee averages over the prior.

## What this implies for matroids

On a [hard record prior](../rivals/HARD_SPLITS.md), let R be the record cost
rate and V ≥ δn the membership variance. Fix k. Take

    d = floor(2^(aR/k)),    m = n d

for a sufficiently small absolute a > 0 depending on δ and the cost
constant. The learner costs at most δRn/2 for large R. By the
[record variance inequality](../exchanges/EXCHANGE_PACKING.md#consequence-for-the-main-conjecture)
we have E |G(P) − G(Q)| ≥ δn/2 for the two greedy bases. Yet every
fixed k-round transcript agrees with probability at least 1−2/d.
The bound includes the following.

* A fixed minor of rank at most k has the same optimum in both
  orders except with probability at most 2/d. At each greedy step
  ask for the minimum among labels still raising rank. Likewise for
  corank using the reversed dual. We can test d such minors at once.
* At **any fixed candidate basis B**, for each outsider x take the
  maximum exchangeable insider, and then compare it to x. With
  k = 2 the expected number of outsiders with a changed answer or
  flag is at most 2n/d. The dual list enjoys the same bound. One
  can use a single maximum over the fundamental circuit for the flag
  alone. This permits dense lists of proposed inequalities.
* In particular take any inversion matching of the basis disagreements,
  even chosen after seeing P,Q. Count pairs (b,x) with b in B,
  x outside B, B−b+x feasible, and **all** insiders exchangeable
  with x cheaper than x in P. Each counted reversal changes that
  outsider's flag. Thus the expected count is at most 2n/d. No
  matching rule had to be fixed in advance. A menu of s fixed
  reference bases allows a bound 2sn/d even if the reference is
  chosen after seeing both orders.

Another way to use (1) is after any linear-cost preparation. If every
remaining posterior coupling with expected misses above n/96 could
be distinguished with constant advantage by some bounded-round,
bounded-size test, applying the theorem with m a sufficiently large
constant times n would give a prediction within n/96. As in the
[adaptive reduction](../trees/ADAPTIVE_PACKING.md#a-sufficient-condition-for-solving-arbitrary-matroids),
minimax on prediction loss and comparison cost followed by repair
would give the universal linear bound. The next example limits the
version without preparation.

## A linear difference invisible to single extrema

Use the [binary translation construction](SHIFT_PAIRS.md#a-hidden-translation)
with n = 12r and uniform shift. There are 2r consecutive target
pairs. Each possible left-right address is paired for at most one
of the r shifts. Greedy takes the first of each pair. Keep the
auxiliaries in their prescribed regions. Randomly partition the pairs
into three consecutive groups with floor(r/2) pairs in each outer
group and the rest in the middle, uniformly for these sizes. Order
each group by fixed left index, keeping pairs consecutive. Orient
each pair by an independent fair coin.

Reveal the shift, the ordered blocks, and the orientations of the
first and last floor(r/2) blocks. Resample the remaining orientations
independently to obtain Q. This is a posterior coupling: the shift
can be learned as in the construction, the three groups found
by two linear selections on left representatives, and the outside
orientations compared. This costs O(n) comparisons. No comparison
in this procedure depends on a middle orientation.
The two bases differ by at least r/2 winners in expectation.

Fix any set containing s target labels, possibly also auxiliaries.
For its minimum to differ, the first touched block must be a resampled
block with **both** ends in the set. With a,b left and right targets
the expected number of such complete pairs before the position test
is at most ab/r ≤ s²/(4r), by the random shift. Given the shift,
at least s/2 blocks are touched. For a difference, all must avoid
the initial floor(r/2) positions. For r ≥ 3 this has probability at
most (5/6)^(s/2), by sampling without replacement. Thus

    Pr[minima differ] ≤ s² (5/6)^(s/2) / (4r) = O(1/n).

The same holds at the other end for maxima. A fixed batch of d tests
therefore detects a difference with probability O(d/n). This coupling
is easy to distinguish once the shift is known: compare both ends
of a uniformly chosen target pair. The example separates fixed probes
from probes chosen after a common preparation. It is no lower bound
for unrestricted optimisation.

## Formal scope

[Lean](../../LinearMatroid/ExtremaPacking.lean) proves existence and
minimality of the tight heights for ordered constraints, and stability
under dropping any unmarked report. The bound on marked reports is n−1.
Sampling, minimax and the applications are written proofs.
