# Half the anchors by moving one outsider at a time

[Stopping auxiliary repair early](TAIL_VOTES.md) gives linear comparison duels when most true anchor prefixes have bounded directed cut value.

[A fixed outsider pool](PROBE_POOL.md) makes the inspection size independent
of the distance for fixed error radius, with a quadratic bound over a field.

[Embedded cores](RESERVE_CORE.md) show that the auxiliary solve can
contain an arbitrary matroid even when the probes need no preparation.

We can obtain the sharp [unit probe bound](STABLE_PROBES.md)
by a local search. This gives two additional properties.

* The identities of the mistakes are certified in two **fixed local
  problems**. In one, every cheap reply is a winner. In the other,
  every dear reply is a loser. Neither claim need hold globally.
* With **unsorted anchors**, one auxiliary optimum on two copies of
  each anchor suffices. We then use expected O(m) comparisons to
  produce and ask the entire batch, without recovering the order.

## The two local problems

Given candidate minimum bases A,B, contract their intersection and
restrict to their symmetric difference. Write X = B−A and Y ∪ Z = A−B
for the two disjoint bases of size d in this minor M. Y consists of
m designated anchors. Put the anchors in cheap-first order with public
tie breaking and write Pᵢ for the first i.

Split X into tested labels J and reserves R. Compare each x in J
to one anchor. We want cheap x to win in M/Z restricted to J ∪ Y
and dear x to lose in M/R restricted to J ∪ Y. By
[local completion](LOCAL_LIST.md#the-best-completion-of-a-local-order),
these two facts imply the respective charge bounds |G−A| and |G−B|
for the original optimum G. Both local tests inspect exactly J ∪ Y.

## Local search

For any set S let t(S,x) be the first i with x spanned by S ∪ Pᵢ,
default m+1. Its value is the sum of the marginal ranks of x over
these sets for i from 0 through m. Put D = Z ∪ J. Maximise

    Φ = Σᵢ [r(D ∪ Pᵢ) + r(R ∪ Pᵢ)],

breaking ties in favour of larger |J|. Stop at **any** split with no
improving single transfer. Each move increases (d+1)Φ + |J| by at
least one, and this integer is at most 2d(d+1)(m+1)+d. With a known
anchor order, structural work uses only ranks.

By taking the difference of the two scores we obtain

    x in J  ⇒  t(R,x) ≤ t(D−x,x),
    x in R  ⇒  t(D,x) < t(R−x,x).

For tested x, independence of X makes the left threshold positive
and Y ∪ Z spanning makes the right one at most m. Thus D is independent.
Compare x with **any** anchor in the inclusive interval on the first
line. A cheap x is independent even over D−x and all anchors before
the comparison anchor. A dear x is spanned by R and the anchors
through that anchor. This proves both local guarantees.

## Why there are enough tests

Scan Y once over D and once over R. Every anchor winning over D
also wins over R. Suppose instead that yᵢ wins over D but loses
over R. Its fundamental dependence over R ∪ Pᵢ₋₁ must use some
reserve x free over D ∪ Pᵢ₋₁, since otherwise yᵢ is already spanned
there. More explicitly, take a minimal spanning subset for yᵢ.
Removing that x from the subset and adding yᵢ spans x by exchange.
Hence

    t(R−x,x) ≤ i ≤ t(D,x),

contradicting the strict transfer test. The first scan accepts
m−|J| anchors and the second accepts at most |J|. This proves
2|J| ≥ m. The tie preference matters even with a single anchor.

## An auxiliary optimum in place of sorting

Form a matroid on two coloured copies of Y. Red and blue subsets
F and H are feasible together if X has some split with

    R ∪ F independent,       Z ∪ J ∪ H independent.

Indeed take the [matroid union](../adaptive-tests/UNION_PILOT.md)
of two copies of M, with X available in both, Z only in blue and
each coloured anchor available only in its own copy. Contract all
of X ∪ Z, independent by assigning X red and Z blue. The resulting
rank is m by the size bound and the all-blue anchor solution.

Solve this one minimum basis problem, giving red priority within each
anchor. Take **any** witnessing split for the answer. With this split
fixed, the colour scans are just ordinary greedy over R and D. Indeed
their combined answer is feasible, and omitting an available greedy
win would contradict lexicographic optimality at the first difference.

This split is a local optimum above. For any other split with D
independent, its two scans through each prefix together accept at most
as many copies as the union optimum. The corresponding initial rank
sum is always |X|+|Z|, so Φ cannot increase. If Φ ties, the counts
agree at every full anchor prefix. At a single-copy increment, the
other split cannot gain red where the optimum had only blue, by the
greedy rank bound through the intermediate red prefix. Thus the other
split accepts at most as many red copies. The optimum accepts exactly
|J| red copies, since both colours fill to rank d. Another split
therefore cannot increase |J| at equal Φ. Finally a move making D
dependent must add x from R with t(D,x)=0 and t(R−x,x)>0. It strictly
decreases Φ. This covers every single transfer.

In particular H ⊆ F by the scan inclusion. The red basis R ∪ F gives
all the comparison targets. For x in J take the maximum of the F
members of its fundamental circuit. This set is nonempty by independence
of X. Its maximum is precisely the anchor at t(R,x), since each greedy
prefix spans the corresponding full prefix modulo R. These |J| ≤ m
[set maxima](../../THEORY.md#verification-and-sampling) and the probes
cost expected O(m) additional comparisons. Only anchor keys are used
to prepare the batch. For two candidates of distance d > 4k, taking
m = 4k+1 suffices to refute at least one radius-k claim.

The auxiliary solve still costs comparisons. It is a single rank-m
problem on 2m labels with paired keys. For many competing pairs we
would also need to share the work across them. The sorted sample
method already shares one order across the entire menu.

## Checks

[Lean](../../LinearMatroid/ReserveSplit.lean) proves the rank bridge
used in the scan inclusion directly from diminishing returns, the
inclusion and half bound given the strict transfer test and rank
counts, the transfer arithmetic and the local rank implications.
The potential construction, union reduction and cost analysis are
written proofs.

[Finite checks](../../scripts/check_reserve_split.py) test every split
on the 797 binary and Vámos table pairs of the fixed-point tests.
They also run coloured greedy by retaining every feasible witness,
check each final witness is locally optimal and reconstruct all its
targets by circuit maxima. Of 1,528 local optima, 15 were strictly
worse than the global score. All met the bound.
