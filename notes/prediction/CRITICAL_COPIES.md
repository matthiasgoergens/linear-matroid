# What a hard prior can hide in adjacent pairs

[Fixed packet layouts](../packets/PACKET_ESCAPE.md) can lose a quarter
of all membership bits to hidden adjacent pairs. A genuinely hard
prior for arbitrary comparison algorithms would have a further
restriction. At a critical rank fraction strictly above one half,
even finding **the union** of linearly many such pairs with few
stray labels would be too much information.

We use the [critical density priors](CRITICAL_DENSITY.md), conditional
on failure of universal expected linear comparisons. Write n for
the number of labels, G for the true greedy basis, ρ = r(E)/n and
θ for the limiting rank fraction. Use the original unpaid critical
construction with score equal to guesses minus 24 times mistakes.
A cheap procedure uses expected O(n) comparisons. It may know the
prior. All small-order statements are in expectation as n grows.

## Repeated labels in the auxiliary test

A cheap procedure may specify a matroid on occurrences of original
labels, at most q per label for **fixed** q. Use the original weights
with public ties. Let w be its rank, u its number of occurrences
and e the number of greedy winning occurrences labelled outside G.
Neither the procedure nor the decoder needs to compute these winners.

For fixed t > θ up to one, let s > 0 be the easy score guarantee per
label at rank floor t. Then

    s E (w − t u)₊ ≤ 24 E e + o(n).                              (1)

In particular E e = o(n) implies E (w − ρ u)₊ = o(n).

As in the [one-copy argument](CRITICAL_DENSITY.md#why-even-an-unsolved-auxiliary-problem-cannot-gain-density),
contract a maximiser of t|C|−r(C) in the auxiliary problem.
Every remaining subset has rank at least t times its size, and at
least (w−tu)₊ occurrences remain. Winners lift to the auxiliary
optimum. Apply the easy predictor on those occurrences. Every
comparison costs at most one original comparison. Scoring against
the original memberships instead loses at most 24e in total.

Number each label's occurrences injectively from 1 to q. Keep the
guesses in a uniform random layer. They have distinct labels and
their expected score is the total transferred score divided by q.
The critical prior bounds this by o(n). Multiply back by fixed q.
The final assertion follows by first fixing t and only later taking
t down to θ.

## A fractional test with no denominator bound

Choose a set S and reservations z_i in [0,1] on S cheaply. Write
B = E−S, z(T) for the sum over T, and define on A ⊆ B

    f_z(A) = min_{T ⊆ S} (r(A ∪ T) − z(T)).

This is submodular by taking intersection and union of minimisers.
Each visible increment is between zero and one by the same bounds
for rank. Let x_i be its greedy increments in the true order on B.
Define the leakage L = Σ_{i in B−G} x_i. The effective reservation
cost includes any shortage of exterior rank. With dual rank r* put

    C(z) = z(S) + max_{U ⊆ S} (|U| − z(U) − r*(U))
         = r(E) − f_z(B).

The equality uses U = S−T and the dual rank identity. If z is the
restriction of a convex combination of bases, the maximum is zero
since the complementary combination is feasible in the dual.

**Theorem.** For every fixed t > θ as above,

    s E (ρ|S| − C(z))₊ ≤ 24 E L + s (t−θ)n + o(n).              (2)

In particular E L = o(n) forces E (ρ|S| − C(z))₊ = o(n).

To see this, round each reservation **up** to the next multiple
of 1/q, obtaining z'. Raising reservations only decreases exterior
increments. Indeed for A ⊆ A' take minimisers T of f_z(A') and U
of f_z'(A). By submodularity and z' ≥ z their costs sum to at least
the costs at (A,T ∩ U,z) and (A',T ∪ U,z'), proving the claim.
The total decrease is at most z'(S)−z(S) since both endpoint minima
decrease by between zero and this amount.

Use the [symmetric copy matroid](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
of q times the normalised function f_z'−f_z'(∅), with q copies
of every exterior label. Its errors e are at most qL. Its rank w
satisfies

    w/q ≥ f_z'(B) ≥ ρn − C(z) − n/q,

since f_z'(∅) ≤ 0. Apply (1), divide by q and use
(t−ρ)|B| ≤ (t−θ)n for sufficiently large n. For each fixed t,
let n grow first and then let q grow, removing s n/q at the
level of the limiting normalised inequality. This order of limits
allows arbitrary precision in z without assuming a cheap predictor
on a growing number of copies.

## Where do good reservations come from?

For analysis, take any convex combination of bases g that fills
every true prefix just before and just after an exterior label.
The combination can depend on the full order. Every exterior
coordinate is the true greedy bit by differencing. Its restriction
z* to S has C(z*) = z*(S). Moreover f_z* has exactly the true
exterior greedy increments. For any exterior prefix A,

    r(A ∪ T) − z*(T) ≥ g(A)

for every T ⊆ S. Equality holds by extending A to one of the
saturated true prefixes and using its inside labels for T. The
empty prefix also works.

If the supplied z has distance h from z* in sum of absolute
differences, the leakage is at most h. First decrease to the
coordinatewise minimum, then increase to z. The monotonicity
and total-change bound in the rounding proof give this claim.
Also |C(z)−C(z*)| ≤ h by the endpoint formula.

**Adjacent pairs.** A pivotal pair consists of consecutive labels
whose swap changes the greedy basis. Such pairs are disjoint and
can be flipped independently, because every later pair sees the
same predecessor set. Let h count labels in S outside all pivotal
pairs wholly in S. Use z_i = 1/2 throughout S. Average G with the
basis flipping all these internal pairs. This fills all required
prefixes and has reservation distance h/2. In particular

    L ≤ h/2,         C(z) ≤ |S|/2 + h/2.

For the latter inequality compare z to z* in the dual shortage
formula. With θ > 1/2, fixing t sufficiently close to θ in (2)
now shows that E |S| ≥ ηn for any fixed η > 0 forces E h = Ω(n).
The pairing, its order and the set of exceptions are never inputs.

This also applies to longer hidden runs. For example suppose S
is covered, except for o(n) labels in expectation, by disjoint
intervals in the true order. In each interval the slice contracting
all earlier labels has a convex combination of bases with all
coordinates at most a fixed a < θ. Use z_i = a throughout S.
Combining the slice bases independently with greedy elsewhere
gives a witness g. Its inside reservations on covered labels are
at most z, so neither leakage nor dual shortage increases there.
Only the exceptions cost anything. Thus E |S| = o(n). For uniform
slices the condition is simply rank fraction at most a.

At θ = 1/2 the adjacent-pair conclusion gives no contradiction.
The longer-run test still applies below half density. None of
these arguments discovers the set S on arbitrary inputs.

[CriticalCopies.lean](../../LinearMatroid/CriticalCopies.lean)
checks score summation, error transfer and exterior density
arithmetic, the two-minimiser inequality, the dual rank correction
and saturation arithmetic. [Half elimination](../projections/HALF_ELIMINATION.md)
gives the two-copy construction for pairs. The fractional
projection, critical-prior application and limiting arguments
above are written proofs.
[Finite checks](../../scripts/check_critical_copies.py) exercise
3,000 fractional projections, including 580 with positive dual
shortage and 720 internal pivotal pairs.
