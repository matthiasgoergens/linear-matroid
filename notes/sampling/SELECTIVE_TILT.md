# What a smaller sample still has to hide

Use the [exact feedback prior](../prediction/FEEDBACK.md), of size n,
rank r and exact comparison rate R through size N ≥ 2. All statements
apply to this **one** prior, including experiments designed with it in
hand. Write

    η = (r/n − 1/4)₊ + 1/R.

We do not know if η can approach zero. We derive restrictions on
such a sequence and a positive algorithmic test for improving on
ordinary sampling. Only comparisons cost anything.

## Buying a little less than half

Fix 0 < δ ≤ 1/8, put p = 1/2 − δ and l = log₂(2/δ).
Take an independent Bernoulli p sample S. Give a predictor the
**exact** minimum basis of S and its full Karger survivor set K.
It can spend C expected comparisons anywhere on the input and
propose any D ⊆ K for deletion. Write G for the full minimum basis.

For some absolute c > 0, with the empty set worth zero,

    E[ |D| 1{ |D ∩ G| ≤ c |D|/l } ]
       ≤ O(n(δ² + η l²) + C/R).                              (1)

There is no requirement to recognise when the proposal succeeds.
The same statement holds for contracting a batch with few errors
in its proposed membership, or for mixing both signs, as detailed
below. The extra comparison cost for testing is O(n l²).

At the quarter-rank endpoint a saving of δn in the first solve
increases the size of the second by about δn. But the **net**
overrun is only quadratic. So a linear-sized improvement in δ,
even one succeeding occasionally, would matter.

For example, let K₀ be the filter of any fair product mask, possibly
coupled to S by extending it. Allow the predictor to see those coins
as well, drawn without reference to the order. Let A be the
order-dependent majority survivor mask of [quarter feedback](QUARTER_FEEDBACK.md).
For either target Z = K₀ or Z = A, a proposed mask B satisfies

    Pr[ |B △ Z| ≤ c' δn/l ]
       ≤ O(δ + η l²/δ + C/(R δn) + η/δ²),                   (2)

for an absolute c' > 0. Thus on a putative hard sequence with η → 0
and C = O(n), the limsup hit probability for each fixed δ is O(δ).
One may also let δ go to zero with √η = o(δ). Even the exact smaller
sample solution would not buy a constant chance of approximating A
at that resolution. The corresponding mean error is Ω(δn/l) in
this regime. These are conditional obstructions to a particular
strategy, not a lower bound on general optimisation.

## Why the tolerance is inverse logarithmic

The [repair calculation](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
can charge ordinary comparisons and exact requests in different units.
For any 2 ≤ L ≤ R, a mask with k wrong bits can be repaired exactly
at expected comparison cost

    O(R (n/L + k log₂(2L))).                                  (3)

Indeed run its finite hierarchy, pricing each terminal label at L/2
in the calculation and implementing it at cost at most R. The expected
bill in the calculation is at most 3n + 48 L k log₂(2L) since the
last scale exponent 2^h is at most 2 log₂(2L). Multiply by 2R/L
and an absolute constant to cover both terminal calls and scans.

To try D, delete it and solve the restriction to K−D exactly at cost
at most R(|K|−|D|) in expectation. This is a mask with at most
2|D ∩ G| errors. Every remaining global winner persists, and the
restriction rank cannot increase. More generally force any proposed
bits on D and solve the remaining minor. By [batch forcing](../prediction/BATCH_SPILL.md)
each erroneous bit causes at most one additional error in aggregate.
In both cases we can repair on the original ground. Use
L = ceil(δ⁻²). If L > R the right side of (1) already dominates n.
Otherwise for an absolute constant J ≥ 1 the repair costs at most

    J R (δ² n + l e),

where e is the number of wrong guesses on D. This permits an error
fraction proportional to 1/l on D, even when |D| is much smaller
than n. A single repair square would only give a square-root bound.

## Checking the batch and taking the saving

Choose b = 1/(8Jl). Sample t = ceil(64 ln(2/δ)/b) independent uniform
labels from D with replacement, skipping empty D. Check each predicted
bit by comparing the label with all others and reading its greedy
rank increment. Accept if the error fraction observed is at most b/2.

Conditional on the input and proposal, when e ≤ b|D|/4 acceptance
has probability at least 1/2 by Markov. When e > b|D|, the lower
tail Chernoff bound gives probability at most exp(−tb/8) ≤ δ⁸.
On rejection solve K directly. On acceptance use the preceding
smaller solve and repair. Against the baseline R|K|, an accepted
proposal of error fraction at most b saves at least (7/8)R|D|
before the additive JRδ²n. For worse proposals the expected extra
term from false acceptance is at most JR l n δ⁸. This is O(Rnδ²).

The initial call costs at most Rpn on average. The filter costs
O(n) expected comparisons and E|K| ≤ r/p. Hence

    pn + E|K| − n ≤ (δ² n + r − n/4)/p.                      (4)

Comparing the total cost of this always-correct algorithm with nR
proves (1), taking c = 1/(32J). All random choices for validation
and repair are fresh. One may also run this algorithm on any input
using an available uniform exact rate in place of R. The proof of
the upper cost bound does not require a prior.

## From a mask to deletions

For a rate u sample with filter K_u the centred sum

    rank(sample) − u |K_u|

has second moment at most n. Scan in the true order. Survival of
the next label is known given earlier coins, and its own centred
coin has conditional mean zero. This proves the claim by summing
orthogonal increments, even conditional on the order.

Write d = r − E rank(S). The plain two-call algorithm on this prior
costs at most R(pn+(r−d)/p) + O(n), so d = O(n(δ²+η)) and
r ≥ n/4 − O(n/R) by the fair version. Consequently

    |K| ≥ n/2 + 3δn/4

except with probability O(δ + η/δ + 1/(nδ²)), by Markov on
r−rank(S), the second moment bound and
1/(4p) ≥ 1/2 + δ. Similarly |K₀| ≤ n/2 + δn/4 except with
probability O(η/δ + 1/(nδ²)), using rank at most r.

For A use the conditional disagreement D_π of the two fair filters
in [quarter feedback](QUARTER_FEEDBACK.md). On each order

    |A| ≤ E[|K₀| given π] + D_π ≤ 2r + D_π,
    E D_π² = O(n²η).

Thus |A| ≤ n/2 + δn/4 except with probability O(η/δ²). The
1/(nδ²) term is absorbed here since R = O(log₂(2n)) by sorting the
record input.

Both targets contain G. On a hit outside the exceptional events,
D = K−B has size at least δn/4 and loses at most c'δn/l winners.
Take c' ≤ min(1/4,c/4) and apply (1). This proves (2).

## Before any sample solve, change only the confident labels

There is a separate local bound on this same prior. Spend C expected
comparisons to obtain a history H, then draw a fresh fair pilot T.
Put q_i = Pr[i survives T | H,T]. For any fixed 0 < h ≤ 1/2,

    h² E #{i : |q_i−1/2| ≥ h} ≤ O(nη + C/R).                 (5)

In fact the threshold and sign can be optimised **at each H**,
maximising h² times the conditional expected count over T. It is
important to choose them before seeing T. A posterior tail of mass
m at advantage h earns order mh². Using only the average advantage
in the [paired edit](TILT_PAIR.md) would earn order m²h²/n.

Condition on H. Mark the m labels in expectation with q_i ≥ 1/2+h.
Promote absent marks independently with probability h, giving
marginal rate (1+h)/2 conditional on all other pilot coins. Solve
only this edited sample and filter. Let d be the expected number
of included marked winners divided by (1+h)/2, f the expected
total number of survivors. Then

    (1/2+h)m ≤ (1+h)d,       (1+h)d/2 + (f−d)/2 ≤ r.

Indeed the old included marked winners have mean at least
(1/2+h)m/2 since each mark ignores its own coin. Adding marks
cannot decrease their total winner count. Also d bounds the actual
mean marked survivors from above. Turning a pilot coin on can
only remove other promotions, so inclusion and survival are
nonnegatively correlated conditional on the other raw coins.
The same argument bounds unmarked survivors by twice their
included wins. This is the [joint edit](JOINT_TILT.md) calculation.
The total expected size of the two solves is at most

    n/2 + hm/2 + f ≤ n/2 + 2r − h²m/3.

For q_i ≤ 1/2−h instead remove sampled marks independently with
probability h. Write d for mean marked survivors. The included
marked winner count cannot increase and is at least (1−h)d/2
by the same conditional correlation argument. Thus

    (1−h)d ≤ (1/2−h)m,       (1−h)d/2 + (f−d)/2 ≤ r.

Now n/2 − hm/2 + f ≤ n/2 + 2r − h²m/3. Compare with nR to get
(5). Arithmetic for real parameters follows directly, or by taking
limits of rational edits. Integrating the tail gives O(n√x) total
mean absolute advantage and O(nx log(2/x)) total mean square for
x = min(1,η+C/(nR)).

For actual global winners there is an even simpler one-sided bound.
Pin every label with Pr[i in G | H] > 1/2 into an otherwise fair
sample. For m pinned labels and expected k pinned sample winners,
the expected survivor count f satisfies k+(f−k)/2 ≤ r. Thus the
two calls save k−m/2 against n/2+2r. Every pinned global winner
persists, giving

    E Σ_i (Pr[i in G | H] − 1/2)₊ ≤ O(nη + C/R).

[Lean](../../LinearMatroid/SelectiveTilt.lean) proves the two
selective edits' inequalities, the pinning calculation, restriction
error count and repair price conversion. The edit coupling, expected
costs, validation and concentration arguments are written proofs.
