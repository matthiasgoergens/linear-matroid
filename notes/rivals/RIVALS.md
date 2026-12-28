# Which two labels compete?

[Merging competing packets](PACKET_RIVALS.md) uses sampled
contractions to discover small groups, with an O(d³) approximation
to the best maximum connectivity of unions of groups of size at most d.

[The last nonlocal rival](RIVAL_BLOCKS.md) gives expected
O(n log(2 + log* n)) comparisons at bounded fractional tree load
and width, allowing unboundedly many groups per target.
[Hidden translations](RIVAL_SHIFTS.md) force large load for fixed trees.

Suppose both labels fit in the current independent set. They can
still compete for the last place after other choices. In U(2,3)
any two fit, yet comparing the first two lets us find the loser
with just one further comparison.

For distinct a,b contract a random subset S of the other labels.
Forget everything except a,b. Score one if both are nonloops and
together have rank one in this minor, zero otherwise. Equivalently

    D(a,b | S) = r(S+a) + r(S+b) − r(S) − r(S+a+b).

This is exactly when swapping adjacent a,b after prefix S changes
greedy. Compare **expected** scores q(a,b) under the same exchangeable
subset law for each pair. Give each specific subset of size s mass
w_s. Two choices are independent inclusion with fixed probability
p in (0,1), or mixing p uniformly in [0,1]. The latter is the
[threshold partner probability](PIVOTAL_GRAPH.md) with zero offsets.
It gives w_s = 1 / ((n−1) binom(n−2,s)). No real weights are needed.

**Result.** For every nested quota system in strict bin normal form,
each label's highest-scoring rivals are **exactly the other members
of its bin**. The scores also determine the order of the bins up to
reversal. Any exchangeable law with full support works. In particular
this recovers the private pairs of the staircase and treats all
pairs equally in a single uniform bin.

## Three labels suffice to compare scores

Fix a,b,c and S omitting all three. The rank terms cancel to give

    D(a,b | S+c) − D(a,c | S+b) = D(a,b | S) − D(a,c | S).

Thus q(a,b)−q(a,c) is a sum of the right-hand differences weighted
by w_s + w_{s+1}. We need only consider the three-label minor at S.
Mixing in the third label has no effect on the sign at that context.

Two useful consequences apply to arbitrary matroids.

* If interchanging a and b is an automorphism, b maximises a's
  score. Indeed if a,c are parallel nonloops after contracting S,
  so are b,c, hence also a,b. The maximum need not be unique.
* Suppose replacing a by b or b by c in any set missing the
  replacement never lowers rank. Then q(a,c) ≤ min(q(a,b),q(b,c)).
  If a,c are parallel nonloops over S, b is a nonloop since a is.
  The pair a,b adds at most the rank of a,c, so all three are
  parallel. Use cancellation at each common endpoint.

These arguments compare actual probabilities even though the two
pairs have different sets of eligible contractions.

## Strictness in a chain of quotas

Bin i has mᵢ labels and adds hᵢ places, with 0 < hᵢ < mᵢ.
A set is independent if its size in every prefix of bins is at most
the sum of the corresponding hᵢ. Later labels can replace earlier
ones in any independent set, hence never lower rank. Bin mates are
interchangeable.

Let a,b,c have indices i ≤ j ≤ k. If j < k then q(a,b) > q(a,c).
To witness strictness choose S through bin j with exactly h places
filled in each bin except i, where we use hᵢ−1. Omit a,b,c. Even
if i=j there is room to omit both. Now a and b each fit, together
they overflow prefix j, and a,c fit together because bin k adds
at least one more place. All other contexts have the weak sign.

If i < j then q(b,c) > q(a,c). Fill through bin k, leaving one
vacancy in bin j and omitting a,b,c. Then a is a loop over S,
while b,c are parallel nonloops. This also works when j=k.

Consequently row maxima recover the bins. Between any three distinct
bins the unique lowest score joins the two extremes. This determines
betweenness. Choose either bin never occurring in the middle as the
first, then sort the others by decreasing score against it. With
one or two bins the statement is immediate. Test both orientations
using unweighted ranks, taking successive prefix rank differences
as capacities and checking the presentation. For the integrated
law duality preserves all scores by complementing S, so reversal
ambiguity is natural.

This supplies the layout for the [linear quota solver](../heaps/LAMINAR.md).
It does not say the cheaper member of each staircase pair always
wins. For example both last-bin members may win if they are the
two cheapest on a two-bin staircase. In a uniform matroid of rank
r strictly between zero and n, competition occurs precisely at
|S|=r−1. The integrated score is 1/(n−1) for every pair.

## Exact scores versus sampling

The gaps can be exponentially small even with just two bins of size
m ≥ 2 and gains m−1,1. This is uniform rank m with only the first
bin forbidden as a basis. Take a,b in the first bin and c in the
second. On S omitting the triple, a,b compete without a,c competing
exactly when S consists of all m−2 remaining first-bin labels and
nothing else. This follows by checking the only forbidden m-set.
The integrated score gap is therefore

    w_{m−2} + w_{m−1} = 1 / ((2m−2) binom(2m−3,m−2)).

For example, under the common-context estimator with masses
w_s+w_{s+1}, the difference is a single rare Bernoulli event.
Enumeration is free in the comparison model. A small Monte Carlo
sample need not reveal the correct ordering. Conversely this
particular matroid is easy to optimise even if one starts with
ordinary selection and checks the exceptional set.

For arbitrary matroids, [hidden rank windows](UNIFORM_WINDOW.md)
can make uniform-prefix statistics exponentially close to those of
ordinary selection while retaining an arbitrary instance as a minor.
The open direction is to choose contractions using the structure
already found, or adapt them to comparisons. One possible test is
to look for chains of interchangeable groups separated by strict
score inequalities, then check the actual rank implications before
using the chain.

[Lean](../../LinearMatroid/Rival.lean) proves the indicator formula,
cancellation, clone and three-label inequalities, and their weighted
combination locally. The bin witnesses and reconstruction above are
written proofs. [Exact tests](../../scripts/check_rivals.py) cover all strict bin
sizes and gains through ten labels for p=1/2 and the integrated law.
