# A short description of which pairs to compare can arrive too late

[A random level](LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](../packets/SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

[Sorted rows](../prices/CHAIN_PROBE.md) let us handle exponentially many possible
lists of comparisons. In a row the target is known, the forecast
opponent can depend on the record, and the possible opponents are
already sorted. Can we drop that last condition if the comparisons
in each record are disjoint?

**No.** On an infinite sequence of sizes n there are public menus of
at most 2^n perfect matchings of the labels with the following property.

1. See the menu and make arbitrary adaptive weight comparisons.
2. Stop comparing. Now receive the index of one requested matching.
3. Predict which label is cheaper in each of its n/2 pairs.

Even allowing **one wrong prediction per 64 pairs in expectation**,
the first stage costs Ω(n log* n) expected comparisons in the worst
case. The matching and order are fixed before the algorithm tosses
its coins. Predictions may depend on the whole matching. No certificate
or simultaneous success on all requests is needed.

Each request is just minimum basis selection in a direct sum of
rank-one pairs. If told it in advance, we would spend n/2 comparisons.
This is a lower bound on a shared preparation, not on optimising
one known matroid. In particular it does not show that one matroid's
possible optima generate comparably difficult requests.

## How to hide many bits in one permutation

Start with n singleton packets. At one level the packets have size s.
Group them publicly into parents of b = 2^s children each. Inside
every parent permute the children as whole units. Internal orders are
preserved. The new packet size is s·2^s. Iterate h levels, starting
at s = 1 and choosing n to be the final packet size. Thus h is of
order log* n. For example the first sizes are 1, 2, 8 and 2048.
The same idea of shuffling large groups occurs in the
[packet obstruction](../packets/PACKET_TREE.md).

Here is the distribution on a parent's permutation. Begin with one
list of its children in public ID order. In each round pair consecutive
members of every current list. Independently flip a fair bit for
each pair. Send one child to the low list and the other to the high
list according to that bit. Retain pair order inside each new list.
In the final order all low descendants precede all high descendants.
After s rounds every list is a singleton.

For example on four children A B C D, the first two bits might give
low A D and high B C. The next two bits compare A with D and B with C.
The order D A B C encodes all four choices.

Run the same round in parallel across all parents at that level.
It encodes n/(2s) independent bits. A level therefore encodes n/2
bits and the whole order encodes M = hn/2 independent bits. All
queries revealing a round are determined by **earlier** bits.

## One matching reads a whole round

For every paired pair of children match their s members by public ID
within each child. All s comparisons give exactly the same bit, even
after later levels permute ancestors. Together they form one perfect
matching. Pair orientation can be recovered from the public child IDs.
The menu includes every possible matching for every round and level.
At a given level only the earlier bits of that level affect the
matching. In fact the binary decision tree of depth n/2 for that level
has fewer than 2^(n/2) internal nodes, and we only need nodes at round
boundaries. Thus the menu has size at most h·2^(n/2) ≤ 2^n for h ≥ 2.

Choose the request by picking a uniformly random one of the M bits
and giving the matching for its round. This choice can be made before
any comparisons. For a fixed order and first-stage transcript, predict
a bit using a uniformly random copy of its pair. The average error over
bits and copies is exactly the expected fraction of wrong pairs on the
request. Giving the forecaster the true prefix lets it reconstruct
the matching even if it guessed earlier bits incorrectly.

## Paying for the bits

Fix all coins, including the copy used for every possible bit. Write
T for the transcript and e for the total number of incorrect causal
predictions of the M bits. Every deterministic first stage satisfies

    E[|T| + e] ≥ M/32.

Here is an elementary counting proof. For any fixed hypothetical
transcript, assign a word reward 2 per correct prediction and 1 per
mistake, multiplied over its bits. Total reward over all words is
3^M, by branching on the next true bit. Put k = M/16 (integral for
h ≥ 3). If |T| + e < k, the actual transcript belongs to the fewer
than 2^(k+1) short strings and gives reward at least 2^(M−k).
Thus the fraction of such words is at most

    2^(2k+1) (3/4)^M ≤ 1/2.

This proves the displayed bound. Average back over coins. The error
allowance gives E e ≤ M/64, leaving E |T| ≥ M/64 = hn/128.
With binary entropy the chain rule also gives
E |T| ≥ M (1 − H₂(δ)) for any average error δ below one half.
Indeed the next bit given transcript, coins and preceding bits has
the same conditional entropy as its error indicator. Apply concavity,
then use prefix-freeness of each deterministic comparison transcript.

[MatchingAdvice.cost](../../LinearMatroid/MatchingAdvice.lean) proves the
elementary bound for arbitrary maps from bit strings to transcripts
and arbitrary forecasts using a transcript and the correct prefix.
The packet construction, reduction from requests and probabilistic
interpretation are written proofs. [The check](../../scripts/check_matching_advice.py)
exhausts the 256 encoded orders on eight labels and samples a
three-level example, testing the matching and decoding assertions.

## Implication for the search for linear comparisons

A method that aims to settle most edges of *every* potential exchange
matching by preparing against its short code alone faces this barrier.
Even guessing directions is too much. The next useful condition has
to exploit more structure, for example the sorted lists of possible
partners, or how the **same known rank function** restricts which
matching can matter on a particular order.

[Planting a level](PLANTED_LEVEL.md) lets the algorithm choose just
one directed matching from the menu and still forces Ω(n log* n)
comparisons at fixed error.
