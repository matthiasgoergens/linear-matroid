# Why a hidden level cannot be encoded as a basis

The [planted level](PLANTED_LEVEL.md) is hard to find even though
it is named by just log₂ h bits, where h = Θ(log* n). Could we
encode the search as matroid optimisation by adding fallback answers
on the unpromised orders?

**Any total partition into conjunctions of comparisons needs
2^Ω(nh) cells** to predict the planted level with success 2/3.
This holds even for a random choice of partition with a decoder
that knows the coins. The lower bound is tight in the exponent.
Totality just on the public shuffle family suffices.

Consequently even an oracle returning the exact optimum basis of
**any adaptively chosen matroid** on the same n ordered labels
requires Ω(h) calls in expectation on some promised input, if these
are the only weight queries. More generally, charge n per such call
and one per ordinary comparison. The lower bound is Ω(nh).
This separates two search problems. It gives no superlinear lower
bound for optimising a single matroid.

## Lists that preserve large sets

Use the construction of [the matching menu](PLANTED_LEVEL.md)
with h = 4k+1 and n = 32p. Write b = 2^(p/8) for sufficiently
large k. Impose one extra property on the lists. For each level j
and every conjunction A of comparisons on that level, require

    |νⱼ(A) − μⱼ(A)| ≤ 1/(4b),

where μⱼ is the uniform word law and νⱼ is the uniform list law.
There are at most 2^(n²) conjunctions per level, since repetitions
and order do not matter. The extra failure probability is at most

    2h · 2^(n²) · exp(−2^p / (8b²)) = o(1)

by the same independent sample bound. Thus we can keep both
previous list properties. Whenever μⱼ(A) > 1/b we now have
νⱼ(A) ≥ 3μⱼ(A)/4.

## Counting the cells

Fix the coins. First use the unconditioned experiment with uniform
hidden level J. Under the null law μ all words are independent
and uniform. Under planting at j only word j changes law.

Each comparison reads a single level. So a cell C is a product
of conjunctions Aᵢ, one per level. Suppose the decoder guesses g
on C. Ignore coordinate g and consider the other 4k projections.

* If at least k have null probability at most 1/b, then μ(C) ≤ b^(−k).
* Otherwise at least 3k have null probability above 1/b. For **each**
  such j, planting at j puts probability at least 3μ(C)/4 on C.
  Indeed only one factor in the product changes. On C the guess
  is wrong for every one of these j.

For N cells the first case covers at most N/b^k null mass.
The rest must be covered exactly once. Adding the errors and
averaging over the h choices gives

    Pr[wrong level] ≥ (9k / (4h)) (1 − N/b^k).

This is where both totality and disjointness enter. The bound
survives averaging over coins. For N ≤ b^k/8 the lower bound tends
to at least 63/128. Conditioning on the unique-promise event costs
o(1). In particular success 2/3 requires log₂ N = Ω(nh).

For the other direction, specify every sibling permutation.
At packet size s there are n/s children in total and at most s
bits per child to describe its position. Thus nh bits suffice.
Each description is a conjunction and the full order determines
the hidden level on the promise.

## A stability bound for the whole answer

For a partition with N cells we can compare the joint law of
(J, cell) to an independent uniform J and a null cell. Strengthen
the list accuracy to 1/(bn), still with o(1) failure probability.
At any cell of positive null mass the number of small projections,
now including the guess, is at most log_b(1/μ(C)). For all other
projections planting loses at most a 1/n fraction of the mass.
Sum just the positive deficits of the planted law against the null
law to bound total variation by

    1/n + H₂(cell under μ) / (h log₂ b)
        ≤ 1/n + (log₂ N) / (h log₂ b).

In particular for a fixed matroid, **the entire optimum basis**
jointly with J is within O(1/h) of a null basis and independent J.
This also holds after conditioning, up to o(1). An arbitrary
postprocessing of that basis can guess J with probability only
O(1/h), even given the public lists. This statement concerns laws.
It does not assert that replacing one word typically leaves the
basis unchanged in a coupled pair of runs.

## Adaptive calls

An optimum basis is specified exactly by the conjunction that
every feasible single exchange goes from a lighter to a heavier
label. Distinct weights give a unique answer. A fixed transcript
therefore remains a conjunction even when each successive matroid
depends on all preceding answers. With budget D the transcript
partition has at most 2^D cells by encoding each basis as an n-bit
mask and each comparison as one bit. The codes are prefix-free
for fixed coins. All other computation is free and weight-blind.

Cap the algorithm before exceeding D = floor(kp/16), guessing
arbitrarily on timeout. Complete any behaviour outside the promise
to a total tree, retaining the budget. Its error is above 0.45 for
large k. An original error at most 1/3 thus requires a constant
probability of timeout. This proves the expected cost claim.
The same proof charges log₂ of the branching factor for any
total query whose answer regions are conjunctions.

## Verification

[LevelPartition.lean](../../LinearMatroid/LevelPartition.lean)
proves the product bound for small projections, the sum of missed
plantings for large projections and the combined cell inequality.
Use a common denominator d for all projection probabilities,
multiply by the ignored factor μ_g(A_g), then sum over cells.
The list existence, partition argument and oracle reduction above
are written proofs.
