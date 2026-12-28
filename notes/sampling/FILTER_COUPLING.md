# One paid sample, a different extension for each label

[Group insertions](GROUP_VICTIMS.md) turn variation into extra
certificates for stratified samples and overlapping random groups.
They also improve the independent single-label bound.

[A symmetric rank table on pairs](PAIR_KERNEL.md) lets two selections
settle three quarters of the labels. The remaining quarter can carry
an arbitrary balanced matroid. Even on ordinary lifted pairs, choosing
the sample after comparisons can beat every fixed sampling law.

[Ordinary sampling](SAMPLE_CUT.md) uses the same distribution for
the recursive call and the rank analysis. These can be separated.
The new condition is a finite linear programme using only ranks.
Its dual prices give a test for when this particular method fails.

In particular we can use Matthias's suggestion of **sampling pairs
together**, even with an arbitrary matroid and arbitrary order. The
example below has two complementary bases and linear girth. The
paired filter pays for itself with a linear margin, while the plain
independent filter fails to do so at every sampling rate.

## The algorithm

Fix a matroid M with n labels, a strict order to minimise and an
integer b ≥ 1 independent of n. Write F(A) for the greedy basis on
A. Prepare the following before accessing the order.

* A distribution on paid sets S.
* Nonnegative weights w(T) on virtual sets T.
* For each label i, couple the draw of S to a request Tᵢ containing
  i. Each T must have probability at most w(T) **separately for
  each i**. On every outcome require r(Tᵢ − S) ≤ b.

Draw S once and purchase F(S) by one recursive call. Draw all the
requests given this same S, for example conditionally independently.
Keep i just when i belongs to F(S ∪ Tᵢ).

**Theorem.** All global winners are kept. The expected number kept
is at most

    Σ_T w(T) r(T).                                            (1)

The extra cost is O(n log(2+b)) expected comparisons on every order,
with free structural computation. Thus at price a per recursive
label the expected number of certified losers minus the price is
at least

    n − a E|S| − Σ_T w(T) r(T).                               (2)

Indeed global winners survive restriction, and a kept i belongs
to F(Tᵢ) by the same argument. For each T sum only over i in F(T).
There are r(T) such labels and each contributes probability at most
w(T). The different requests never have to be simultaneously equal
to T.

For cost, F(S) predicts each augmented answer. Old losers stay out,
at most b new winners enter and at most that many old winners leave.
Alternatively extend F(S) without comparisons to a basis on S ∪ Tᵢ.
It misses at most b winners. The [batch correction theorem](../batches/BATCH_CORRECTION.md)
applies to n rows with sum of squared misses at most nb². For bounded
cardinality additions the implementation is especially simple.
Insert one new element per unfinished row per round. One batched
set-maxima call finds all circuit maxima for the round, updating
each basis exactly. There is no need to learn the order of F(S).

One can also exploit an earlier comparison transcript. In testing i
omit from Tᵢ − S all labels known more expensive than i. This leaves
its bit unchanged. If a subset C of S is known cheaper than every
remaining addition, replace the rank bound on the additions by their
rank after contracting C. All new winners are independent over C
by the greedy prefix test. The prediction bound still holds. Charge
the preparation separately and use (1) conditionally on its history.

## Designing the masks

Take a law μ with constant marginal p > 0 and use w(T) = μ(T)/p.
For each i it suffices to simulate a mask of law μ given i present,
using only bounded-rank additions to the paid set and any deletions.
This gives E r(T)/p as the bound. The paid law can be different.

* For independent whole blocks of size at most b and rate p, use
  the same law for S and force just i's block on. Here (1) is
  equality. The augmented mask itself has the conditional law.
  The same works for blocks of bounded rank regardless of size.
* For overlapping groups activated by independent coins, include
  the union of the active groups. If the union of groups incident
  to i has rank at most b, redraw just their coins conditioned on
  at least one success. This is valid when the resulting inclusion
  marginals are the same for every label. Retaining old activations
  as well can only help rejection.
* For fixed-size sampling of m ≥ 1 labels, buy only m−1 uniformly.
  To make Tᵢ, add i if absent. Otherwise add a uniformly random
  missing label. By symmetry this gives a uniform m-set containing i.
  This saves one paid label. It also illustrates why we allow
  different laws.

In the [paid critical game](../prediction/PAID_DENSITY.md) work on the reversed
dual, of rank k. For **every** accessible constant-marginal law with
paid size pn in expectation and p = 1/(2a), (2) forces

    k − E r(T) ≤ (1−p/2−θ_d)n + o(n).

This includes choices made after O(n) expected comparisons. At the
endpoint every such sample must almost span, even for adversarial
bounded groupings. For any two legal couplings to the same virtual
law from the same paid law, run both from one solved S and intersect
their kept sets. The expected bound improves by half the expected
symmetric difference of the two sets. Thus at the endpoint these
two responses must also agree up to o(n) expected bits. Unlike the
[independent-mask boundary theorem](MASK_BOUNDARY.md), this last
claim uses a common paid draw.

## What would defeat every such design?

Fix the allowed triples (i,S,T) from the rank rule above, so that
T always contains i and the singleton is always available. Give S
mass c(S), with Σ c(S) = 1. For each i route mass c(S) out of S
along allowed triples. Denote the nonnegative flows by f(i,S,T)
and impose Σ_S f(i,S,T) ≤ w(T) for every i,T. This exactly models
the couplings by disintegration. Minimise the bill

    a Σ_S c(S)|S| + Σ_T w(T) r(T).

**Dual formula.** The minimum equals

    max_y min_S [ a|S| + Σ_i min_{T allowed for i,S} y(i,T) ],

where y ≥ 0 and Σ_{i in T} y(i,T) ≤ r(T) for every T.
Indeed attach y to the incoming capacity constraints. The coefficient
of w(T) after adding the priced excesses is nonnegative precisely
under this rank constraint. Each outgoing mass chooses its cheapest
allowed destination, then the probability distribution chooses its
cheapest S. Finite LP duality gives equality. For the basic rank
rule one can make prices nonincreasing in T by replacing each price
by its minimum over subsets containing i. This preserves all the
inner minima by downward closure.

This is an obstruction for the **rank bill** only. For example in
the uniform matroid of rank n/2 set y(i,T) = min(1,n/(2|T|)) for
nonempty T. For |S| = s every allowed T has size at most s+b if
b < n/2. At a = 1 the bill is at least

    s + n min(1,n/(2(s+b))) ≥ n − b,

by considering s+b below and above n/2. Yet selection solves this
matroid in linear comparisons. Incorporating the order can matter.

## A separation with no short circuits

Let n = 2m be divisible by 32. Pair the labels and put h = n/32.
Take the [lifted pair matroid](../adaptive-tests/PAIR_ORACLE.md#lifted-pairs) of rank m,
allowing at most h complete pairs in an independent set. Its rank is

    r(A) = min(m, |A|, number of pairs met by A + h).

This follows by taking one per pair met and filling up with second
members. The two transversals are complementary bases and the
smallest circuit has size 2(h+1).

Take a = 1. For independent labels at any rate q > 0 the expected
number of pairs met is m(2q−q²), a lower bound on expected rank.
Thus ordinary filtering certifies at most nq/2 losers in expectation
while paying nq. This comparison uses just the ordinary rejection
rule, without the extra [eviction certificates](MASK_BOUNDARY.md).

Instead include each pair together with probability 1/4. The
expected rank is at most m/4+h. By (2) the net gain is at least

    n − n/4 − 4(m/4+h) = n/8.

For price a the same experiment gives (3/8−a/4)n. Both bounds
hold for every order. The example establishes a one-step saving.
An exact linear recurrence would need savings also on the resulting
minors or a different method there. In general, if a minor-closed
family admits a positive linear margin in (2) at a = 1 throughout,
solve S recursively, filter, then solve on the retained restriction.
Both children together have expected size at most (1−Ω(1))n, giving
expected linear comparisons by summing over generations. The
unweighted LP can choose the designs. No such uniform margin is
claimed for arbitrary matroids.

## Verification

[Lean](../../LinearMatroid/FilterCoupling.lean) proves safety and (1) for
integer tables after clearing denominators. Each column is assigned
a submultiset of the virtual rows. The price lemma checks the
corresponding column inequality for weak duality. The LP equality,
cost analysis and examples are written arguments. Run
`python3 -B scripts/check_filter_coupling.py` for all 4,096 binary three-row,
four-column matrices with overlapping cycle groups, and exact paired
versus independent expectations at three sizes.
