# What if we get every nomination from a basis?

[Parallel filters](EXTREME_ROUNDS.md) give a binary lower bound and an unconditional block upper bound for polynomial batches.

[Claude's question on adapted levels](https://github.com/matthiasgoergens/linear-matroid/blob/wild-labels/SHORT_GAPS.md#41-adapted-bases)
asks how far a basis chosen from the unweighted structure can go.
There are tight orders where **every fixed basis gets only O(1)
distinct nominations in expectation**, in both polarities. This
persists through adaptive choices of bases.

One oracle call chooses any basis and returns the minimum of every
fundamental cocircuit, including its own basis member in the row.
The dual version returns maxima in reversed optimisation. Equivalently
one may request all fundamental circuit maxima of a primal basis.
The replies include the inequalities each extremum proves. Internal
comparisons made in finding the extrema are private to the oracle.

**Result.** On a connected self-dual family with n labels, even
promised tight orders in both directions, the number of adaptive
rounds for exact optimisation is

| Calls per round | Necessary and sufficient rounds |
| --- | --- |
| One basis | Θ(n) |
| Up to n bases in parallel | Θ(n/log n) |

The lower bounds apply to worst-input expected rounds, even for
randomised rank-sized predictions missing at most n/16 winners in
expectation. Allowing o(n) expected ordinary comparisons in addition
does not help. The upper bounds are deterministic under the promise.
The oracle restriction matters. The same matroid has a simple linear
comparison algorithm on **all** orders.

## Lifted pairs

Take [the lifted pairs](../prediction/POSTERIOR.md#a-limit-of-the-slack-lower-bound)
with m = 4k pairs and n = 2m. Independent sets have size at most m
and contain at most k full pairs. For augmentation at the double
limit the larger independent set meets more pairs, and otherwise
any fresh element works. A basis with d doubles has d holes, so
complementing preserves the family of bases. Any k+1 full pairs
are a circuit. This implies connectedness and girth and cogirth
2k+2 (smaller sets satisfy both bounds).

Permute the pairs uniformly and orient each independently by a fair
coin. Each pair appears consecutively. Greedy takes both elements
of the first k pairs, the cheaper member of each of the middle 2k,
and neither member of the last k. This is tight. Until the double
limit the successive proper closures are just the selected labels.
Thereafter and before the rank cap, the closure consists of the
pairs met so far. At full rank the closure is everything. Thus every
new flat layer is listed consecutively with its chosen winner first.
The reversed dual has the same property.

For comparison, on arbitrary orders select the k smallest of the
m pair maxima, combine them with all pair minima and select the
m cheapest in the union. This simulates greedy up to the final
rank cap, in linear comparisons.

## One common pool per basis

For B a basis, each row of b in B contains b and every outsider x
for which B−b+x is a basis. There is a set of outsiders from at
least k distinct pairs contained in **every** row.

* If d < k, every outsider works. There are m−d pairs with outsiders.
* If d = k, both members of every hole work in every row.

Use one representative per such pair. The cheapest representative
bounds every row minimum from above. On a fresh random order the
first represented pair occurs at expected position at most m/k = 4
by sampling without replacement. So at most eight distinct labels
are nominated in expectation. Self-duality gives the reverse bound.

An adapted level i of a basis B has B meeting each of the successive
greedy flats of ranks i−1 and i in a basis of that flat. The unique
new B member's fundamental cocircuit avoids the earlier flat and
contains the greedy winner of level i. Indeed the earlier B members
span the earlier flat and adding that new member spans the next one.
The level winner is therefore the row minimum. Different levels give
different nominees. This proves the same O(1) bound on adapted levels.
The converse implication fails. In a uniform rank-two matroid
with order 1,2,3,4 and basis {3,4}, both rows nominate 1 and there
are no adapted levels.

## A transcript simulation

Maintain a private exposure of pair positions and orientations.
Conditional on this history, the unseen pairs occupy the remaining
positions by a uniform bijection with fresh independent orientations.
The algorithm need not receive any of the extra information.

An ordinary comparison costs at most two exposures. For a parallel
round of q ≥ 1 basis calls, use the chosen common pools. Until k/2
pairs have been exposed, each pool still contains at least k/2
unseen pairs. For minimum calls expose unseen pairs from the cheap
end until each pool has been hit by a pair unseen at round entry.
For maximum calls do the same from the dear end, counting hits from
the original unseen order, reusing any positions already exposed.
All row answers can now be read off. Every still hidden pair is later
than the new hit for each minimum call and earlier for each maximum
call. The stopping test uses only exposed data, preserving the
conditional law. Stop the analysis if the total exposure reaches
k/2, charging that event below. It is enough to truncate the scan
at this threshold even if no replies have yet been supplied.

For either end, conditional on entry, the chance a specified pool
is missed in the first t unseen positions is at most (1−1/8)^t.
A union bound over q pools and summation of min(1,q(7/8)^t) gives
O(log₂(2q)) expected new exposures. The two ends can be analysed
separately on the same random permutation. In particular using both
polarities in one round costs only a constant factor.

The proof even permits choosing a different minor in each call by
deleting and contracting at most k/4 labels in total **per call**.
Extend a minor basis with a basis of the contracted labels, then
complete it using deleted labels. This works since the free and
contracted ground is already spanned. Any full basis swap on free
labels remains an independent set of full minor rank after the swap
and contraction. Thus the common pool loses at most k/4 pairs.
Use 1/16 in place of 1/8. The same argument works in the dual.
One can also discard up to k/4 pairs from the common pool instead
by suspending that many outsiders in a full-basis call.

## Paying for success

Let Z be total exposures up to stopping or completion. On completed
histories at least 2k−Z middle pairs are untouched. For each one
the expected symmetric difference between any prediction and the
true answer on that pair is one, since its orientation is still fair.
On stopped histories use zero. Thus the expected symmetric difference
is at least

    2k − 4 E Z,

since 4Z ≥ 2k whenever stopped. The n/16 miss guarantee for a
rank-sized prediction implies expected symmetric difference at most
n/8 = k. Consequently E Z ≥ k/4. The conditional estimates sum even
for adaptive stopping times, giving the necessary bound

    E [ordinary comparisons + Σ rounds log₂(2q)] = Ω(n).

Here the sum is over nonempty rounds and q is the actual batch size.
Draw the private coins first or include them in the history. Averaging
over the random orders gives the worst-input conclusion.

This also bounds the expected number of distinct nominees ever
returned by calls on full bases. Before stopping they all belong to
exposed pairs. On stopping, even n nominees cost at most 16Z.
One extra call tests a final proposed basis. Thus producing a basis
with linearly many adapted levels in expectation needs the same
order of resources, even when the algorithm can choose polarity.

## Matching upper bounds on consecutive pairs

One call can test the minimum or maximum of **any k+1 full pairs**.
Leave k of them empty, put one member of the target pair in B and
double k pairs outside the test. Fill all remaining pairs singly.
The row of the target member consists exactly of the test set.
Use the dual for maxima. The same basis therefore realises many
tests with common padding.

For one call per round, choose a constant number of overlapping
sets of size k+1 covering the remaining pairs,
as long as at least k+1 remain. Find the earliest pair among the
returned candidates by a tournament. Compare two candidates by
a test containing both padded with remaining pairs. Retain the
returned pair even if it came from the padding. The true earliest
is among the initial candidates and always survives when tested.
Repeat for the first k and, in reverse, the last k. Each middle
pair can now be queried with the last k pairs as padding. In fact
one basis with those holes, the first k doubled and the middle
pairs single returns every middle minimum. This costs O(n) calls.

For n calls in parallel peel t = ⌊(log₂ m)/8⌋ extreme pairs per
round for sufficiently large m. Here is a deterministic design.
With N ≥ 3k pairs remaining, take n independent uniform (k+1)-sets
of them. For any two specified pairs x,y and any set T of at most
t other pairs, one test includes both and avoids T with probability
at least c·2^(−t) for an absolute c > 0. Indeed inclusion costs a
constant and, conditional on it, successive exclusions each have
probability at least 1/2 for large k. The chance all tests fail
is at most exp(−cn·2^(−t)). There are at most m^(t+3) requirements,
so a family meeting all exists and can be found by unweighted search.

For each of the earliest t pairs x and every later y, take T to
be all pairs earlier than x. A test witnesses x before y. Thus the
replies identify the ordered first t pairs by successively removing
the certified minimum. Peel until k are identified, using just the
required part of the final batch. Restart from the full set for the
other end and finish as before. This proves O(n/log n) rounds.

## Scope

[PairOracle.lean](../../LinearMatroid/PairOracle.lean) checks the count,
capacity, density, exposure, orientation, stopping loss and prefix
certificate steps. The probabilistic simulation and construction
remain written proofs. [Guarded cubes](GUARDED_CUBES.md) allow sets
of arbitrary size including pair comparisons in each round. Their
lower bound concerns a different query model.

[The checker](../../scripts/check_pair_oracle.py) enumerates all feasible swaps
for 64 bases at k = 1 and 10,560 at k = 2. It verifies self-duality,
the common pool bound and availability of every padded test. It also
checks tightness and the greedy answer on all 384 promised orders
at k = 1.
