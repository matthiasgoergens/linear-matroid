# Sorting almost all of an unknown subsequence

[Deterministic retries](../entropy/BUCKET_RETRY.md) recover ordered buckets with unknown deletions and simultaneous guarantees for every correct partial proposal.

[Deterministic chain joins](../trees/CHAIN_JOIN.md) certify almost all of
every monotone subsequence simultaneously in linear comparisons.
The local version limits disagreements on disjoint intervals even
when their relative order is arbitrary.

Suppose someone hands us a menu of ordered lists of labels. One of
them, S, is in the true weight order. We don't know which one, and
the labels outside S may be interleaved arbitrarily. Can we recover
enough order to use this promise?

**Theorem.** On n labels, for any fixed ε > 0 and a menu of L lists,
we can produce a **certified sorted subsequence C** using expected

    O_ε(n + log₂ L) comparisons,

such that E |S − C| ≤ εn for **each** correct list S. There is no
bound on |C − S|. The algorithm doesn't identify S. Each guarantee
is over fresh coins on a fixed input, with no distributional promise.

In particular a menu of exp(O(n)) partial orders of the winners
suffices if each specifies a list in full or has bounded width on its
specified labels. For width d expand each to at most d^n linear
extensions by repeatedly removing a minimal label.

The [bucket advice](../entropy/BUCKET_ADVICE.md) guarantee allowed deletions
at a cost proportional to their number. Here S can omit most of the
ground set for free. What we pay for is missing a member of S.

## Why this matters for matroids

Take a reference set B, even dependent or of the wrong size. Let G
be the greedy optimum. Suppose some correct list covers the mistakes
B △ G except for e labels. Force B's predictions outside C, contracting
P = B − C and deleting the rest outside C. Solve on C by scanning its
certified order. Add back P. The result H satisfies

    |H △ G| ≤ 2 |(B △ G) − C|,
    E |H △ G| ≤ 2(e + εn).

Indeed, delete first. All true winners still present survive, so at
most the number of deleted winners can enter. Now contract P. Every
free winner was a winner before contraction. At most the number of
false positives in P can disappear from the free set of winners,
since the rank drop is at most |P| and the true winners in P were
still winning. Thus the number of changes inside C is bounded by the
mistakes outside C. No independence of P was used.

With B empty, it suffices to forecast **just the order of the
winners**. With B the whole ground, just the losers. With an arbitrary
prediction only the ordered corrections matter. Another option is two
menus for the two types of errors. Apply the theorem twice and merge
the two certified lists, ignoring duplicates.

This supplies masks for [additive refinement](../cuts/ZERO_FIRST.md) if B is
empty. Each prefix of C alone could still have large total slack.
Instead scan C, obtaining the independent set I. Use just I as a
mask. Its slack is |I − G| ≤ |G − C|. Completing I arbitrarily to a
basis misses at most |G − C| winners, so we don't even have to solve
a large residual cell.

Thus it suffices on every minor to prepare B and a menu with expected
linear comparison cost, log size O(n), and expected e ≤ n/48. Take
ε = 1/48 and use [fresh square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
on the resulting prediction with expected Hamming error at most n/12.
A single menu on the original instance gives a prediction, with no
claim of linear exact recovery on that promise alone.

## The algorithm

Give the proposals initial positive weights of total one. Fix positive
integers b and q. For each correct S of starting weight w(S) we show

    E |S − C| ≤ (n + log₂(1/w(S)))/b + 48 n/q,                 (1)
    E comparisons = O(n (b + 1 + log₂ q)).

For the menu theorem use uniform weights, b at least
2(1 + (log₂ L)/n)/ε rounded up and q at least 96/ε rounded up.
The empty input is immediate. All proposals consist of distinct
labels. Ties in actual weights are resolved by label.

Process labels in a uniformly random permutation. Maintain one
certified sorted list, initially empty. At x let i be its unknown
slot, the number of currently retained labels cheaper than x.
Slots start at zero. A test i ≥ t for positive t compares x to
the t-th retained label, or is free if t exceeds the list length.

1. Each proposal containing x forecasts a slot j. Use the slot
   immediately after the **last already retained predecessor** of
   x in the proposal, or zero if absent. For a correct proposal
   containing x we have j ≤ i. The other proposals need not be valid.
2. Let W be total current weight. Mark slot zero. Sweep slots from
   left to right, accumulating the mass forecasting each slot. If
   the accumulator exceeds W/2^b, mark that slot and reset to zero.
   There are at most 1 + 2^b marks. Every open gap, including the
   final one, carries at most W/2^b mass.
3. Binary search the marks to find consecutive boundaries m ≤ i < u,
   with a free upper sentinel one past the end. Multiply by 2^b the
   weights of proposals forecasting a slot **strictly between** m
   and u. Do this even if x will be dropped.
4. Draw an independent nonnegative integer T with Pr[T ≥ t] = 2^(−t).
   Set the radius to q² 16^T, capped at n. If i exceeds m plus the
   radius, drop x permanently. Otherwise binary search that range for
   i and insert x there.

The last search takes O(1 + log q + T) comparisons and E T = 1.
The radius draw can stop at the cap. Only the true insertion compares
weights, including the marker search. All forecasts use known labels,
positions and the menu.

## Bounding omissions

Fix any true list S. An x in S with j > m causes S to be boosted,
since j ≤ i < u. Each step at most doubles W. Thus at most
(n + log₂(1/w(S)))/b such labels can occur, on every run.

For the remaining x in S call an attempt long at scale g = q² 16^t
when

    j ≤ m,       g < i − m ≤ 16g.

These disjoint bands account for every other possible omission.
Membership in a band is fixed **before** the fresh radius draw,
including when earlier omissions changed the forecasts. The expected
number of attempts in the band is at most 2^(t+1) times the expected
number of successful insertions in the band.

Partition the true order into consecutive blocks of g labels,
allowing a shorter last block. The algorithm never sees this
partition. Inside each block list the successful band insertions
from S in true order. **Their arrival times strictly decrease.**
Otherwise a cheaper such label y had already been inserted when
x arrived. The forecast j would reach at least through y, leaving
fewer than g positions between j and i, contradicting the band.

Consequently the number in one block is bounded pathwise by the
longest decreasing subsequence of all its arrival times. Adaptively
choosing which labels to keep cannot affect this upper bound. On
a block of at most g labels the probability of length at least l
is at most binom(g,l)/l! by a union bound, hence at most
(e²g/l²)^l. For l ≥ 4√g this is at most 2^(−l), giving mean at
most 6√g. For g ≥ n the band is empty. Otherwise there are at most
2n/g blocks. Thus

    E attempts at scale g ≤ 2^(t+1) 12n/√g = 24n/(q 2^t).

Summing proves (1). The large range is cheap because only the
logarithm of its length enters the binary search.

## A necessary condition on hard priors

For a random correct list S chosen with knowledge of the actual
input, use its distribution as the initial weights, conditional on
any preparation transcript. Averaging (1) replaces surprise by the
conditional entropy of S in bits. The algorithm does not receive S.

On the [record sequence](../rivals/HARD_SPLITS.md#choosing-a-single-hard-sequence)
of rate R tending to infinity, let T be **any** preparation costing
o(Rn) expected comparisons, including coins. Choose any reference
B from T. If S covers the errors except for o(n) labels in expectation,
then necessarily

    H(S | T) = Ω(Rn).

Otherwise along a subsequence take b tending to infinity with
1 + H(S | T)/n = o(b) and b = o(R), and take q = b. The resulting
o(n) expected Hamming error costs o(Rn) comparisons. One level of
[repair using the ceiling solver](../rivals/HARD_SPLITS.md#paying-for-approximate-splits)
then solves exactly at o(Rn) cost, contradicting the record.

In particular this lower bound holds for the true ordered winners,
ordered losers and ordered corrections separately. It still holds
if one conditions additionally on the entire **unordered** answer,
since that costs at most n bits. A counterexample must hide order
information even on the labels where a cheap prediction is wrong.
We have not shown that some cheap preparation always evades this
condition.

## Checks

[Lean](../../LinearMatroid/HiddenChain.lean) checks the weight update and
ticket argument, the decreasing subsequence implication from slot
and rank inequalities, and the scale arithmetic including the finite
geometric sum. The random permutation bound, search implementation
and matroid applications are written proofs. [The checker](../../scripts/check_hidden_chain.py)
runs the weighted searches and audits the certificates and corrections
on binary and Vámos instances. It counts only actual algorithm probes.

[Hidden insertions](RARE_INSERTION.md) give a deterministic simultaneous
bound by forecasting actual ranks and a matching Ω(n/ε) example for
menus with linear description length.
