# Recovering just a positive fraction of short wins

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

[Adaptive cell probes](CELL_GATE.md) allow unsorted lists with
target-specific intervals alongside an unrestricted gate.

[Testing one unrestricted set first](GATE_TAIL.md) removes its incidence
cost and keeps every passing claim when the remaining blocks are sparse.

**Update.** [Partitioning just the endpoints](CONE_BINS.md) can
remove most of the incidences without classifying the targets.

After a comparison transcript P, suppose some winners have short
proofs on the actual order. Nothing is promised about any loser,
or about what happens in other completions. Can we recover those
winners without returning many losers?

**Theorem.** Partition the possible endpoints of win claims into
chains of P. Let D(y) count the chains with a member at or below y
in P, including equality. For fixed d and ε > 0, suppose the
transcript has m comparisons and

    |{y : D(y) > D}| ≤ εn/8

for some constant D ≥ 1. Then in expected
O_{d,D,ε}(n log₂(2+m/n)) further comparisons on each order we can
return a set W such that

* at most εn winners with satisfied listed claims are missing,
* at most εn losers are included.

Use all feasible win claims of length ≤ d to count **every** winner
with an actual proof of at most d comparisons, by
[redirection](REDIRECT.md). Alternatively choose any subfamilies
from P and partition only their endpoints. If the partition is
unknown, exhaustive unweighted search suffices. The algorithm
never needs the set of short-proof winners.

Thus for the [noisy reduction](../certificates/NOISY.md) it suffices to expose just
δn such winners in expectation using expected linear comparisons
on each required two-basis input, with ε = δ/200. Reverse and dualise
for losses. The tail condition above is sufficient on every run.
The proof below also allows a bound on the **expected** tail size.
We have not established such a preparation for all matroids.

For example the condition holds for O(n) comparable pairs by
singleton chains and Markov's inequality. It also holds for a forest
of disjoint sorted lists, with no restriction on their lengths.
A long chain below many mutually incomparable leaves only needs
two chains per downset, including the singleton of each leaf.
Adding the leaves to one common chain would require sorting them.

## The promotion bound

Work with a fixed strict completion. Write G for the minimum basis.
At x, a win claim U requires every z in U to be dearer than x.
All such claims are assumed sound for every completion of P.
A **blocker** is a set of actually cheaper keys Y such that every
listed U has some z in U and y in Y with z ≤ₚ y. It only has to
refute the listed claims. It need not certify a loss.

Fix integers D,t ≥ 1 and let k = D + td. Let B consist of the losers
x with D(x) ≤ D and no blocker of size at most k. For any 0 < q < 1,

    |B| (1−q)^D [1−(1−q^d)^t] ≤ ∑_{y ∈ G} [1−(1−q)^D(y)].       (1)

Here the exponent on the right is D(y). **All targets share one
random deletion.** Mark each chain independently with probability q.
Delete every label at or above any member of a marked chain. Greedy
on the restriction keeps every surviving old winner. Its rank cannot
increase, so the number of promoted losers is at most the number of
deleted winners. The right side is exactly the expected latter count.

To lower bound promotions fix x in B. For each claim U take the
chains of its actually cheap endpoints. This list has size at most d
and is nonempty as x loses. For any chain with cheap endpoints, its
greatest actually cheap member is a **single** cheap key hitting all
claims that use a cheap endpoint there.

Avoid the D(x) chains whose marking would delete x. Greedily choose
t claims with pairwise disjoint cheap chain lists avoiding those
chains. After j < t choices at most D + jd chains are forbidden.
If no next choice existed, taking the greatest cheap member from
each forbidden chain that has one would give a blocker of size ≤ k.

Each chosen list is entirely marked with probability at least q^d.
These events are independent of one another and of x surviving.
When one succeeds and x survives, x wins in the restriction. To see
this, put all labels except x, its forced successors and the
upsets of U before x in a hypothetical completion. This is legal
by feasibility of U. The claim implies that x raises rank there.
Every actually cheaper surviving label belongs to that prefix.
Indeed a cheap label above an endpoint must be above a cheap
endpoint, so it was deleted. Diminishing returns proves promotion.
Summing gives (1). No comparison or recursive solve is performed
on a deleted instance.

## From the bound to the algorithm

Write h for the number of labels with D(y) > D. Take
q = ε/(16D) for 0 < ε ≤ 1 and t = ⌈1/q^d⌉. The survival factor
is at least 1−qD ≥ 15/16 and the second factor is at least
1−exp(−1) > 1/2. The right side is at most h + qDn by a union
bound. Including the high-incidence losers, at most

    h + 3(h + qDn) ≤ 4h + 3εn/16

losers lack a blocker. This inequality is pointwise before taking
expectations. With h ≤ εn/8 the bound is less than εn.

A blocker of size k or less gives [fractional
blocking](FRACTIONAL_CLAIMS.md) with parameter k by sampling it
uniformly. Empty claim families are automatic. Apply that theorem
with skip allowance εn. In fact this application does not need the
LP relaxation. The small integral blockers themselves suffice for
the same heavy-row search. The algorithm does not construct the
blockers. The large constant in k is a limitation of this estimate.

## A more general form

The counting argument permits overlapping deletion sets unrelated
to a chain partition. Give each label y a set I(y) of marks that
delete it, with D(y) = |I(y)|. These sets can even depend on the
actual order, since the search does not use them. For each loser x
and claim U require a list of at most b marks such that

1. activating all listed marks deletes all actually cheaper labels
   in the upsets of U,
2. for each mark occurring at x, one cheap key hits every claim
   listing that mark.

Then (1) holds with d replaced by b in k and in the probability.
The original claim length still controls the cost of pooled search.
For example cover each endpoint upset by at most c blocks contained
in that upset. A mark deletes its entire block. For a claim list
the covering blocks of its endpoints that contain some actually
cheap label. Any cheap member of a listed block hits every claim
listing it. This gives b = cd and D(y) equal to block incidence.
No sorted order within a block is needed.

## Formal scope

[ConeDeletion.lean](../../LinearMatroid/ConeDeletion.lean) proves the
pointwise promotion charge from the rank axioms, the rank implication
for a surviving target, disjoint packing from avoidance, and the
finite double count given per-label event counts. The chain
construction, independent marking probabilities, constants and
algorithmic composition are written proofs.
