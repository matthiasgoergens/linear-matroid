# Repair repeated keys at the ordinary single-use rate

[Square-root repair](../repair/ROOT_REPAIR.md) matches the ordinary rate at
linear total count error. [Combined passes](../repair/HYBRID_PASSES.md)
give O(n H log₂(2H+k/n) log₂(2+k/n)) expected comparisons on n keys
with count error k and H = 1 + log* n.

[Iterating count repair](../repair/PRICE_ROUNDS.md) gives exact expected
O(n + k H log₂²(2H)) comparisons and a separate bound of n H^(1+o(1))
for k ≤ n H^c with any fixed c ≥ 0, H = 1 + log* n.

[Aggregating wins across the public tree](GROUP_FUTURE.md) gives
deterministic prediction in O(m H log₂(2HM)) comparisons for m keys of
multiplicity at most M, H = 1 + log* m. This reduces the denominator
in the sufficient batch-gain condition to H log₂(2H) for H = 1 + log* n.

**Update.** [Changing the reference basis](KEY_FLOOD.md) improves
the sufficient batch-gain target to O(n/(H log₂²(2H))) in expectation,
where H = 1 + log* n.

Give an arbitrary matroid any number of occurrences of n distinct
keys in a hidden strict order. Within each key break ties by public
IDs. Predict the **number** of winning occurrences at each key. Let
k be the sum of absolute errors in these counts. Write

    H = 1 + log* n,    L = ceil(H log₂²(2H)),    P = L ceil(log₂(2L)).

**Theorem (written proof).** We can recover the exact canonical
minimum basis on every order in expected

    O(n + P k)

key comparisons. Neither k nor an occurrence bound is required.
As usual all structural computation is free. This improves the
[previous repeated-key rate](../repair/CORE_REPAIR.md), replacing its factor
1 + log₂ log₂ log₂ n multiplying L by O(log₂(2L)). It matches
[ordinary single-use repair](../repair/REPAIR_FRONTIER.md) with [FLOOD](FLOOD.md).
An arbitrary batch of matroids uses the same bound with just one
forecast per key for the **total** wins across all problems. Take
the direct sum. Integer submodular increments follow by the
[symmetric copy construction](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies).

Two ideas matter. First, a key that wins some copies and loses others
can have two prices. This lets us spend comparisons per key while
making very few errors per occurrence. Second, a solver expensive
per error can now be turned into one cheap per error but expensive
per key. Use that solver only at the bottom of a short thinning.
Iterating improves the starting rate. Sorting supplies a finite
fallback, so there is no assumed recursive oracle.

We also obtain two bounds that do not require forecasts.

* On V occurrences of n keys, for fixed ε > 0, a deterministic
  prediction missing at most εV winners costs O_ε(V) comparisons
  whenever n = O(V/(H² log₂(2H))). See Section 1.
* For s ≥ P the exact problem with a forecast costs
  O(s⁸ n + k/s) in expectation, or O(s⁸ n + r/s) from scratch
  at rank r. See Sections 3–5. Large exponents simplify the proof.

## 1. Close components on keys

First consider V occurrences in m nonempty groups of at most M
occurrences each. Each group has one key, the groups are in a
strict order, and the order inside a group is public. Write
J = 1 + log* m. For any integer q ≥ 1 one can predict a basis
with at most M m/q **wrong membership bits** using

    O(m J² q log₂(2M))                                      (1)

deterministic comparisons. We give the changes to
[closing components](SEAL.md) explicitly.

At a call on u groups, take the actual local optimum G for analysis.
Form the directed graph of its exchanges from winners to losers,
identifying occurrences of the same group, omitting loops and
coalescing duplicates. Every arc goes strictly forward. Insert
groups in key order with arcs to previously inserted groups still
present. When the new undirected component has more than
a = ceil(log₂ u) vertices, close and remove it. The last group
is its trigger. At the end use the surviving components as terminal
blocks. Every crossing arc goes from a closed block to a group
inserted strictly after its trigger. Removing the trigger leaves
components of size at most a. A trigger can contain winners.

**Advice for the price search.** The hidden plan has a description
of O(u log₂(2M)) bits.

1. Send the win count per group. It determines G. Among bases
   with these counts minimise the sum of public tie IDs. Indeed
   assign primary costs equal to group ranks times a sufficiently
   large integer and secondary costs equal to IDs. The true greedy
   basis is the unique minimum, and all candidates have identical
   primary sum. This works even on an arbitrary projected minor.
2. Take a spanning tree in each block, oriented as in the graph.
   Send indegree and outdegree at every vertex in unary. Any forest
   with these degrees in the now known graph has exactly the right
   partition. In a prefix of the block order, total outdegree minus
   indegree is zero, and crossings point only out. Thus no decoded
   edge crosses, and the number of edges forbids splitting a tree.
   The decoder need not know that order to find the forest.
3. Name the triggers, their order and their absolute group ranks.
   There are at most u/(a+1) triggers, so this costs O(u) bits.

**Two prices.** Replace each group by two consecutive virtual keys,
outgoing first and incoming second. Compare them using group keys
and public roles. Give an outgoing copy the gap after its block
trigger, or the last gap for terminals. Give an incoming copy the
latest trigger gap among its crossing in-neighbours, or zero.
On every crossing i → j, the outgoing copy of i is before or at
its price, which is at most the incoming price of j, strictly
before the incoming copy of j. The two roles never need a common
price. With parameter b, the [price search](../prices/PRICE_CHAIN.md#3-probe-the-final-chain-once)
therefore certifies every crossing direction except those covered
by O(u log₂(2M)/b) groups, using O(bu) comparisons. This is the
edge guarantee of Sections 1–3 there. Mark a group if either role
is exceptional.

**Actual algorithm.** Enumerate candidate bases and ordered partitions
satisfying the forward crossing condition, the trigger count and
component size tests above. Minimise the number of groups covering
crossings not certified forward. The hidden plan bounds the minimum.
In each block project at the candidate basis, contracting its members
outside and deleting all other outside occurrences. The union of
the block optima misses at most M times the cover size by the
[improving cut bound](../exchanges/IMPROVING_CUTS.md). Every crossing occurrence
edge is covered if its group edge is covered.

Within each block force **all** trigger occurrences to their candidate
bits by contraction and deletion. This costs at most M missed winners
per trigger by single-element exchange. The remaining exchange graph
at the induced basis is the induced graph, so different remaining
group components are direct summands. Recurse on those components.
The answers including the forced bits have the right size and
combine to a basis by the [forward block argument](SEAL.md#why-the-predictions-can-always-be-bases).

A path has at most C J nonterminal calls for an absolute C, since
the next size is at most ceil(log₂ u). The total group count per
depth is at most m. Take b a sufficiently large constant times
J q log₂(2M), and sort at entry if ceil(log₂ u) ≤ 8 C J q or
the size is bounded by an absolute constant. Thus over all calls
there are at most m/(4q) exceptional groups and at most m/(4q)
triggers. Misses add by the triangle inequality and each miss costs
two bits. Terminal sorts are disjoint. This proves (1).

For general multiplicities, split each key's occurrences in public
order into consecutive groups of at most M. Their refined keys are
comparable using the original keys. Now m ≤ n + V/M. To see the
constant-error prediction claim, take M of order H² log₂(2H) and
q sufficiently large depending on ε and the constant in the key
bound. If V > n², just sort the keys. Otherwise J = O(H).

## 2. Start with any repair algorithm

Fix an upper bound N ≥ 2 on the number of original keys and use
H,L,P at N throughout the construction. Suppose we have an algorithm
with expected cost at most

    R (u + P k),       R ≥ 1,                                (2)

on all problems using u ≤ N original keys, with arbitrary public
ties, multiplicities and forecasts. Sorting gives R = O(log(2N)).
We will improve R. A virtual key is always a contiguous subdivision
in the public tie order, or the corresponding reversed order in a
dual. The number of virtual keys may exceed N. In (2) we merge
them back to the original keys, sum the guesses and use the
triangle inequality. Reversing the key order is allowed.

Fix an integer s ≥ P. On V occurrences with u original keys we can
solve exactly at expected cost

    O(R (s⁸ u + V/s)).                                       (3)

Use Section 1 with M = s⁸, q = s². For V ≤ N² the comparison count
is O(s⁵ (u + V/s⁸)), since J = O(H) and H ≤ s. The number of wrong
bits is at most (s⁸ u + V)/s². Feed predicted counts into (2).
Count error is no greater than bit error, proving (3). If V > N²,
sort the u keys instead. Indeed log₂(2u) = O(s⁸ + N/s), as is
seen by splitting at s = √N. No assumption on V is needed.

## 3. Replace volume by rank

On u virtual keys and rank r, even with unboundedly many occurrences,
we can solve at expected cost

    O(R (s⁸ u + r/s)).                                       (4)

Thin whole virtual keys by successive independent fair coins down to
the empty set. Equivalently stop after ceil(log₂(2u)) thinnings and
sort the bottom keys, with expected O(1) comparisons by their second
moment. Solve the restrictions in reverse order. At ascent j, counted
from the top starting at zero, use the [individual occurrence
filter](../batches/OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma) and solve
the retained restriction by (3) at parameter

    sⱼ = s · 2^floor(j/16).

Use this schedule for both this and the next section. Put uⱼ equal
to the number of keys present at depth j. Then E uⱼ = u/2ʲ.
Conditional on the larger set, the expected number of retained
occurrences is at most twice the rank, hence at most 2r. Every
full winner survives. The filter may inspect many occurrences but
its comparison cost is also small. In the notation of the occurrence
filter the sum K of the spanning demands is bounded by the retained
count. Use [logarithmic spanning](../batches/SPAN_BATCH.md), giving cost

    O(uⱼ log₂(2+K/uⱼ)) = O(sⱼ uⱼ + K/sⱼ).

For the inequality split the logarithm using
2+x ≤ (2+sⱼ)(1+x/sⱼ). Empty calls cost nothing. This logarithmic
version is important. Paying the rank at every ascent would fail.
Finally

    Σ sⱼ⁸ E uⱼ = O(s⁸ u),       Σ 1/sⱼ = O(1/s).

The first sum is bounded by a geometric series of ratio 1/√2,
and the second has groups of sixteen terms. This proves (4).

## 4. Replace rank by prediction error

We claim a terminal solver costing

    O(R (s⁸ u + k/s))                                        (5)

on u keys with count error k. This step handles high rank and high
corank simultaneously. Use [symmetric copies](../repair/COUNT_REPAIR.md) to
turn counts into predicted occurrence bits at no increase in error.
There are at most 2u virtual keys after splitting the predicted
prefix from the rest at each key.

Follow the [two-step path](../repair/CORE_REPAIR.md#4-follow-one-path-through-nested-samples)
on fair independent thinnings of these virtual keys, again down
to a bottom of bounded expected sort cost. Predicted winners are
rows and the others are outsiders. Unsampled rows are contracted
and unsampled outsiders deleted. At ascent j first release the
remaining rows of that level and then restore its missing outsiders.

* On release, use the dual occurrence filter. Contract certified
  winning rows and the old winning outsiders. The retained rows
  number at most 2k in expectation, and at most k other occurrences
  win in the residual problem.
* On restoration use the primal filter, delete certified losing
  outsiders and old losing rows, and solve in reverse dual order.
  The retained outsiders number at most 2k in expectation, and
  there are at most k other winners in the reversed dual.

Indeed the number of winning outsiders and the number of losing
rows are both nondecreasing under either operation, by the rank
and predecessor tests in CORE_REPAIR. Their sum at the root is
at most k. For each filter condition on the larger set of its own
side and the current opposite side, leaving the fair thinning
independent. As before K is bounded by the retained count, so
the logarithmic filter cost estimate applies also with the opposite
side always present. The two residual ranks have expectations at
most 3k each. Their key sets are subsets of this level's keys.
Apply (4) separately at parameter sⱼ with fresh coins. The same
two geometric sums prove (5). No step of the algorithm needs k.

## 5. Turn the rate around

Use the construction of [core repair](../repair/CORE_REPAIR.md) for h thinning
levels, with both bottom solves left open. For a problem on u keys
with error k it gives the following accounting, in expectation.

    work outside bottom solves        O(u + (1+h)L k)
    total bottom keys                 O((u+k)/2^h)
    total bottom count error          O(k).                     (6)

Here is the derivation so that the dependence on the terminal
algorithm is explicit. Start with the same path as Section 4, this
time stopping at depth h. Its bottom has at most 2u/2^h keys in
expectation, and error at most k using the inherited forecast.
At each of the two steps of ascent j the retained side is a core
of c individual occurrences with E c ≤ 2k. The other side has v
virtual keys with E v ≤ 2u/2ʲ. Let d be the number of new winners
on that other side, in the working orientation. The crucial point
is Σ d ≤ k over **all** steps. These are disjoint increases in
the two nondecreasing mistake counts.

Use t = floor(j/2) levels of the [independent core recursion](../repair/CORE_REPAIR.md#3-releasing-an-independent-set-recursively).
It passes on leaf problems of expected total rank at most c/2ᵗ + 5d
and expected total key count at most 2ᵗ v + c/2ᵗ + 4d, conditional
on entry. Indeed each depth duplicates the outside key sets at
most twice, partitions the outside winners and leaves at most
half the previous core plus 2d in expectation. Its internal work
is O(2ᵗ v + L(c+td)). Use FLOOD on ordinary core scans, sorting
the original keys instead if the occurrence count exceeds N².
Sum over both steps at each j. The leaf ranks total O(k), the
keys O(u+k), and internal work plus the path filters costs
O(u + (1+h)L k).

For each leaf now do h more fair whole-key restrictions. Only
the bottom of this rank solve is left open. Predict zero there.
The ranks do not increase and key counts shrink by 2^h in
expectation. Each ascent uses the occurrence filter and an ordinary
solve on at most twice the leaf rank in expectation. This adds
O(u+k+hLk) work and gives (6). This use of the rank solve is
different from Section 3. In (6) we use ordinary solvers throughout
the ascent and leave only its bottom for (5).

Now take s = C P for a sufficiently large **absolute** integer C,
and h = ceil(log₂(s⁹)). Use (5) at every open bottom with fresh
randomness. Summing by (6) bounds their expected comparison bill by

    C₁ R (s⁸ (u+k)/2^h + k/s) ≤ C₁ R (u+2k)/s.

All constants in C₁ are independent of C, h and R. The sum is at
most R(u+Pk)/2 by choice of C. Outside these calls, (6) costs at
most C₂(u+Pk), since h = O(log(2L)). Thus from the solver (2) we
have built one at rate

    R' = C₂ + R/2.

Increase C₂ to at least one. Starting with comparison sorting,
apply this transformation ceil(log₂(2+log₂(2N))) times. The
remaining contribution from sorting is bounded by an absolute
constant, and the C₂ contributions sum to at most 2C₂. This is
a finite algorithm. At every use of (2) we call the **previous**
version, even if no key was removed. Its input still uses only
the original N keys. The proof gives a uniform rate for every N.
Set N = max(2,n) at entry. This proves the theorem, and substituting
the resulting constant R into (4) and (5) gives the announced
tradeoffs.

## 6. Consequence for arbitrary matroid preparation

In [unsorted anchors](../packets/UNSORTED_ANCHORS.md), give every label the
priority of its latest sampled weak predecessor in the comparison
order, or a common bottom key. The resulting greedy basis on n
occurrences with m+1 keys misses at most

    j D + n exp(−m(j+1)/n)

winners in expectation, for any j, where D is the maximum gain in
one independent batch. We only need a prediction of this proxy.
Use (1) with M = ceil(H² log₂(2H)), m = floor(n/M) sampled anchors,
and q a sufficiently large constant. There are at most 2n/M + 1
groups. The additional errors can be made any fixed small fraction
of n at deterministic linear cost after finding the supplying
anchors by shared maxima. Taking j a sufficiently large constant
times M gives this sufficient condition on every minor:

    E D = O(n/(H² log₂(2H))) after O(n) expected comparisons.

For an arbitrary implied constant, increase m by a fixed factor
and decrease j correspondingly, increasing q too. If m would exceed
n use all keys and j = 0, in which case the proxy itself is exact.
Then [prediction and repair](../repair/PREDICT.md) gives exact expected
linear comparisons. This improves the double logarithm in the old
condition **without** any [rectangle hypothesis](../packets/PACKET_DISAGREEMENT.md).
The remaining gap is achieving the preparation on arbitrary inputs.

### The same substitution for packets

The [packet thinning algorithm](../packets/PACKET_FLIP.md) also needs only
predicted counts. With H as above, take B = ceil(H² log₂(2H))
in place of its double logarithm and assume O(n/B) packets.
For each fixed ε > 0 this gives expected O_ε(n) comparisons and

    expected misses ≤ εn + e₀ + 2 Σ_{i=1}^h E eᵢ,    h = O(log(2H)),

with the same timestamp inversion errors as there, now evaluated
on the shorter sequence of thinnings. Indeed take the old construction
with accuracy ε/2, choosing 2^h of order B up to constants depending
on ε and the packet bound. Its final number of sampled keys has
expectation O_ε(n/B). Split at M = B, so the expected number of
groups is O_ε(n/B) as well. Apply (1) with fixed sufficiently large
q. This costs expected O_ε(n) and gives expected at most εn/2
wrong bits. The union of the selected packet prefixes changes by
at most that many bits, since absolute count changes sum to at
most the number of changed memberships. In particular worst-extension
packet error O(n/log(2H)) with small enough constant suffices for
the same constant-fraction prediction target.

## Verification scope

[KeySeal.lean](../../LinearMatroid/KeySeal.lean) proves the two-price
inequalities, count decoding given uniqueness, error and dense-cost
arithmetic, geometric schedule bounds and the rate contraction
arithmetic. See also [Seal.lean](../../LinearMatroid/Seal.lean) for the
degree certificate and [CoreRepair.lean](../../LinearMatroid/CoreRepair.lean)
for the path and core estimates. The full algorithm and probabilistic
composition are written mathematics.

[scripts/check_key_seal.py](../../scripts/check_key_seal.py) exercises the new grouped
construction on binary matroids, including mixed triggers, alternative
forest decodings and candidate orders different from the actual
order. It tests the structural inequalities, not comparison rates.
