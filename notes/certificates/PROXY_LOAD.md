# Change the matroid before counting the exchanges

[Simultaneous row mistakes](ROW_DEFECT.md) dispense with N entirely.
The same rows can cost two errors as minima and a linear number
as a binary proxy basis.

The dense exchanges in [hidden shifts](SHIFT_LOAD.md) go away if
we change the matroid a little. How much change can we afford?
Measure it in **greedy winners lost**, in just one direction.
Even the rank and the basis of the substitute can change.

Here is a necessary condition for a superlinear comparison bound.
One hard distribution must defeat **all** substitutes simultaneously,
including ones chosen after seeing the comparisons. In the matrix
case this forces sparse exchange selections even after arbitrary
small linear rank perturbations. We also get a sufficient condition
for exact optimisation, with no solver calls on the substitutes.

## How to spend a rank error

Minimise with consistent tie breaking. Use either polarity, reversing
the order for the dual. Call the target M and the substitute N on
the same n labels. Write G for greedy, with a subscript for its matroid.
Suppose N and M have a common quotient Q with

    r(N) − r(Q) ≤ q.

Every marginal rank gain in Q is a gain in both matroids. Thus
G_Q is contained in both answers. In particular

    |G_N − G_M| ≤ q.                                             (1)

There is no limit on r(M) − r(Q). For matrices [I | A] and
[I | A + D] over the same field, project away the column space
of D. This costs at most rank D in either direction. D can
introduce new nonzeros wherever it likes.

More generally use (1) on every order extending the transcript P.
This is a finite, free test in the comparison model. It can even
be checked just on average given a posterior, as detailed below.

Take any basis B of N. In the bipartite fundamental graph at B
ignore the pairs b,x where P already proves b cheaper than x.
Suspend h₀ outsiders. Suppose g rows have at most d remaining
unsuspended neighbours each. Run d+1 rounds of
[nominations](NOMINATION.md) **in N**. Each row nominates the
cheapest of itself and its unsuspended exchange partners. Suspend
all new outside nominees before the next round.

In a round with h suspensions H and w distinct nominees W, each
nominee wins in N restricted away from H. Indeed all cheaper active
labels lie in the hyperplane spanned by the other rows of a
nominating row. Restriction retains all unsuspended winners and
cannot raise rank, so W contains at most h new winners. Consequently

    |W − G_M| ≤ h + |G_N − G_M|.

Choose the round maximising w−96h, permitting abstention with
score zero. Write z for this maximum. Then h' ≤ 97h+z, hence
wᵢ ≤ 97ⁱ(96h₀+z). By the last round every counted row nominates
itself, having spent a fresh cheaper neighbour whenever it did
not. The selected prediction therefore satisfies

    |W| − 96|W − G_M| ≥ g/97^d − 96h₀ − 96|G_N − G_M|.          (2)

All rounds together cost expected O(n) comparisons for fixed d
by shared set minima. No recursion on N is needed. In particular
(2) still holds pointwise if the proxy is a poor fit on some
orders. [ProxyLoad.lean](../../LinearMatroid/ProxyLoad.lean) proves the
common quotient transfer directly on greedy scans, the amplification
inequality with initial suspensions, and the final score arithmetic.

## Combine with local prices

Fix constants 0 < δ ≤ 1, d ≥ 1 integral, η > 0. Set

    β = δ/(1000 · 97^d),     ε = β/4.

Prepare the groups and offer menu of [local load](LOCAL_LOAD.md)
with these constants in either or both polarities. An entry may
specify a bipartition B and its complement. Use offers claiming
forward pairs across this partition. A claimed pair need not be
an exchange in M or N. The experiment just uses B for the minimum
price side and its complement for the maximum price side.
The menu size bound includes any advice used by the offers.
One can include all masks B. No description of N is needed.

Here is the test on an order. Choose an entry, any N with basis
B as in the entry, and form its fundamental graph. Remove the
pairs certified forward by the preliminary comparisons. A pair
pointing backwards in truth stays available and cannot be hit
by a valid forward offer. Can one retain F with

* at most dn pairs,
* degree at least d on at least (1−δ)n labels,
* fewer than η c_R pairs in every valid offer R of cost c_R?

**Sufficient condition.** On every minor and every order, suppose
expected linear preparation gives, with fixed positive probability,
some entry and N for which no such F exists and which share the
following accuracy guarantee with the target. In the polarity
used for nominations require (1) with q ≤ βn on all compatible
orders. If the low-degree side is unknown require both directions,
as holds for equal ranks. Then exact optimisation takes expected
linear comparisons. One may instead require failure of degree d
on at least δn specified-side vertices for every load-feasible F,
and use only that polarity's accuracy guarantee.

To prove this, run the local price experiment, obtaining P. Its
packing conclusion applies simultaneously to **every subgraph**
of still unverified forward-or-unknown pairs across B. Indeed the
matching argument only uses that pairs hit by valid offers are
forward. The ticket maximisation is done afterwards in the proof.
So N can even depend on P, and the test may remove all pairs
certified by P instead of just the preliminary comparisons.

Apply the packing conclusion to the remaining graph of N. Outside
a set Z of size at most βn, every vertex of retained degree below
d has degree below d after deleting Z. Hence in some polarity
there are at least (δ−β)n/2 such rows, suspending only the opposite
side of Z. Dualising N complements B and reverses the comparisons.
Use the corresponding polarity of M too. By (2) the score is at least

    (δ−β)n/(2 · 97^d) − 192βn ≥ δn/(4 · 97^d).

The algorithm searches all matroids N, bases, polarities and
suspensions for the largest certified right side of (2), using
the worst compatible error. It can abstain. Thus success gives
linear score and failure costs no negative score. The test itself,
its valid offers and the true optimum are never supplied.
Trim predictions to independence and apply the
[noisy prediction reduction](NOISY.md#accumulating-guesses) on
successive ordinary minors. This proves the claim. As throughout,
only comparisons are charged.

## A single posterior must resist every substitute

Suppose the universal conjecture fails. For each integer j choose
an instance and a prior where every experiment of at most jn
comparisons predicting winners in either polarity has expected
score |W|−96|W−G| at most n/j. Such instances exist by finite
minimax. Otherwise a uniform positive score with a fixed linear
budget on every matroid gives the noisy reduction above. Sizes
tend to infinity since sorting suffices for bounded sizes.

After any fixed expected-linear preparation and the price experiment,
with probability tending to one **every** entry and substitute with
posterior mean error at most βn in both directions admits F.
The one-sided version holds as well. Indeed do the same free
search with posterior means. Conditional on P the choices are
fixed, so averaging (2) works without any independence assumption.
A bad transcript would buy the same positive conditional score.
Truncate the complete experiment at jn comparisons, abstaining
on timeout. This loses at most O(n/j) in expectation by Markov,
since score is at most n. Thus the probability of bad transcripts
is O(1/j). No union bound over substitutes is involved.

In particular at the true optimum of a represented M take B to
be that basis and **change the entire fundamental matrix by any
matrix of rank at most βn**. The perturbed graph still has to
admit F, simultaneously for all changes. This applies to the
changed support, including newly created entries. Deleting just
the old edges touched by a low-rank matrix would be unsound.

## Fixed pairs on hidden shifts

Take the public pairs in [section 7](SHIFT_LOAD.md#7-an-unweighted-choice-that-works-for-rank-error).
Use N with independent parallel pairs and all remaining labels
loops. It has rank p = (t+1)mk. The projection there is a common
quotient Q. Since M has rank p+2tm and loses at most 3tm+2,

    r(N) − r(Q) ≤ tm+2.

For **every order**, comparing each pair and predicting its cheaper
member gives p predictions with at most tm+2 false positives.
This is a direct first step with no price offers or learned shifts.
For large k the score is linear. The proxy graph has maximum
degree one, so for d ≥ 2 it also fails the specified-side packing
test on the pair rows for any fixed δ < 1/2 and large enough k.
In contrast the actual graph can defeat the original load test
even with an exponential menu and sublinear preliminary probes.

This example supplies a prediction on the displayed instances.
The all-minors hypothesis for the general recursive criterion is
separate. The [existing multiscale proof](SHIFT_LOAD.md#7-an-unweighted-choice-that-works-for-rank-error)
already gives an exact solver on this family. We do not know how
to obtain suitable substitutes for arbitrary matroids.
