# Certifying a useful part of a hidden decomposition

Suppose one block has a cheap solver but the rest might cost as much
as the original problem. We can still use the cheap solver, even if
the decomposition works on a small fraction of inputs. We will test
its reliability **without solving any of the other blocks**.

## A test for a proposed face

Let N be the direct sum of the minors of M along an ordered partition.
Thus its bases are exactly the M bases saturating every block prefix.
It suffices to know this family of bases, without the partition order.
Write u for the unknown strict cheap-first order. For each N basis B
propose the comparison x before y if

* x belongs to B and y does not, and
* B−x+y is an M basis outside the family.

Take the union of all these proposals, dropping duplicates. Find a
[cover C of the inverted proposals](../certificates/PIVOT_COVER.md)
in expected O(n) weight comparisons. Its expected size is at most twice
the minimum. Unweighted enumeration is free throughout.

**Certificate.** If we knew the greedy answer B of N on u, flipping
its membership bits on C would give at most |C| errors against M.
Consequently we may use this rule just on any subset S for which we
can predict the N bits, adding the prediction errors on S to the bill.

Indeed exchanges from B remaining in N are already correctly oriented.
Move covered B members to the front and covered nonmembers to the back
of u, retaining relative order within each of the three parts. Every
fundamental exchange of B is now correctly oriented, so B is greedy
in this modified order. Each pair in the [inversion matching](../exchanges/INVERSION_MATCH.md)
of B against the true answer has a covered endpoint. If m is the
number of pairs, at least m of the 2m discrepancies are covered.
Flipping gives at most 2m + |C| − 2m errors. This holds simultaneously
for all S and requires no comparison against the unknown B.

[Lean](../../LinearMatroid/FaceScreen.lean) checks the subset error
bound directly from rank tests, assuming the standard spanning
supports of the basis, independence, rank totals and coverage of the
improving support edges. Its proof contracts the covered basis
elements and deletes the other covered labels.

If deleting b labels from u leaves the blocks in order, the expected
cover size is at most 2b. Every proposal goes from a strictly earlier
block to a later one. A reverse exchange would overfill a prefix and
an internal one would remain in N. So every inversion touches a deletion.
The certificate itself remains valid **without any deletion promise**.

## A partial solver bound on hard priors

Use the [local record prior](LOCAL_RECORD.md) with price a = Θ(1/R)
and d = 0.1735. Write λ = 2.001. For any comparison experiment
returning k guesses with e errors and using c comparisons, it gives

    E[d k − λ e − a c] ≤ 0.                                         (1)

Use the parameters n, η, l, F, public offsets and descriptions P of
[hidden minor transfer](FLAG_TRANSFER.md). Put D(P) = h(P) l²/η.
For a subcollection T of P blocks put s(T) = Σ_{X∈T} |X| and
c(T) = Σ_{X∈T} C(M_X), with C worst-input expected exact cost.
For every budget 0 ≤ z ≤ n there is an absolute K (for fixed grid
exponent) such that

    E max_{P,T : D(P) ≤ z} [d s(T) − a c(T) − K D(P)]₊
        ≤ O(a (n + F z)).                                           (2)

An empty maximum is zero. The choice inside the expectation can use
the entire sorted input. Only the budget is chosen in advance.

In particular, take z = n/F. The expected **total size** of all
blocks of cost per label at most d/(2a), in the best such description
on each order, is O(n/R). Here F ≥ Ω(R) by the [general bound](../general/FUTURE_TREES.md).
A single easy block of relative size much larger than 1/R on a
constant fraction of orders would already be impossible. The earlier
bound on completing the whole problem allows the remainder to hide
this gain.

## Proof of (2)

Run the sample, median and count stages of hidden minor transfer,
stopping after a sufficiently large constant times n + F z comparisons
if unfinished. Return no guesses on interruption. On any fixed input
with a qualifying P, the stages finish with probability at least 1/2
by their expected cost. For the resulting N and every such P we have

* deleting b ≤ K₀ D(P) labels leaves the median blocks in order,
* for the direct sum A of P minors, the greedy masks of A and N
  differ in at most 2b bits on **every** internal order.

For the first assertion the surviving cells are contiguous after
deletions because the true P order holds there. The second is the
uniform transfer lemma. Both use the same deterministic median rule.

Find C with fresh coins. With no more comparisons choose a subset S
and a partial predictor for N on S maximising the guaranteed value

    d |S| − a w − λ (j + |C|),

where w bounds expected cost and j bounds expected bit errors on S
for every order. Use the empty report for value zero whenever better.
These are finite optimisations over S and mixtures of comparison trees
without repeated queries, with linear constraints for each order.
Equivalently one may use rational prices within constant factors,
rounding a upwards and adjusting the coefficient of c(T) accordingly.
The local record price itself can be used as a real game parameter
for the existence proof. Fix the chosen predictor before tossing its
fresh coins. Flip its guesses on C ∩ S.

By the certificate this value lower bounds conditional expected profit
on each fixed input, including orders with no good description.
For each qualifying P,T an available competitor solves exactly the
T summands of A, using S their union. Its parameters satisfy
w ≤ c(T) and j ≤ 2b. Thus even after averaging over the cover the
expected value is at least

    [d s(T) − a c(T) − 4λ K₀ D(P)]₊.

Choose the best witness on this input before averaging. The factor
1/2 for completion is harmless. Preliminary comparisons including the
cover cost O(n + F z) in expectation even on unpromising orders.
Now apply (1). For the total-size consequence choose all blocks below
the indicated price and absorb Kz in O(n/R).

## Remaining gap

This rules out useful **parts** in a much larger family of descriptions
on a putative hard prior. It does not show such parts must occur.
The cover test itself uses no expansion or price condition. Those
conditions currently enter when finding a suitable N without paying
for many failed proposals.
