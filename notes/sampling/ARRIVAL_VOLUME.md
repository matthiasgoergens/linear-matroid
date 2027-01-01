# How many labels must recursive Karger filtering send to a solver?

[Two restrictions](BASIS_VOLUME.md) remove the rank charge for optimisation and bound terminal size by the maximum basis distance.

There is a structure-sensitive answer for every matroid M. Let n
be its size, r its rank and b its number of bases. Break ties publicly.
Give the elements independent random arrival times, keeping their
weight order fixed. Count one record whenever the arriving element
belongs to the minimum basis of the elements seen so far. Let A be
the expected number of records. We need no dynamic implementation.

**Results.** On each fixed weight order,

* The least expected terminal volume of the sampling trees below
  lies between A and 2A/ln 2. Moreover
  **|A − ln b| ≤ r** and A ≥ r. Thus the volume is Θ(r + ln b).
* For r positive we can find the exact minimum basis in expected

      O(n + (r + ln b) R(r))

  comparisons, where R(r) is the worst optimal expected rate per
  label through size r. We can use the rate for minors of M.
  All unweighted work is free. Rank zero needs no comparisons.

In particular a factor ln(n/r) in the rank charge can be replaced
by (ln b)/r, with an additive constant. The factor can disappear
even at arbitrarily low density. For instance take r−1 parallel
pairs and one arbitrarily large parallel class of size q. Here the
extra charge uses O(r + ln q) labels instead of O(r log(2+q/r)).
Direct minima also solve this particular example.

## What is charged

At an internal node choose a sample size k and then a fresh uniform
k-subset S. Recurse on S and on the survivor set K, each in restriction.
A label survives when it raises rank over the cheaper sampled labels,
whether sampled itself or not. The second child can use the result
of the first for filtering. Conditional on the past, even knowing
the weights, the choice of k is unrestricted. A Bernoulli sample works
by conditioning on k.

A leaf costs its full size. This includes independent leaves. Internal
nodes get the filtering operation free in this volume calculation.
We require finite expected total node count. This model measures
solver inputs in a particular recursion, **not a comparison lower
bound**. In particular it does not allow deleting coloops or stopping
for free at a recognised easy family. The [uniform harmonic bound](../repair/SAMPLE_POTENTIAL.md)
allows free independent leaves and charges the internal scans too.

## Why the children conserve the arrival count

The first i arrivals form a uniform i-set Uᵢ, with a uniform last
member. Thus

    A(M) = Σ_{i=1}^n E r(Uᵢ)/i.

This is independent of weight order. Each final winner was a record,
so r ≤ A ≤ n.

**Split inequality.** A(M) ≤ E[A(M|S) + A(M|K)].

Expose a uniform arrival order through k. Its prefix gives exactly
the sample distribution required. Conditional on S, the expected
record count so far is A(M|S). Keep the outside arrivals in their
original order, dropping the ones outside K. Interleave the members
of S ∩ K uniformly in random order. Conditional on S this is a uniform
permutation of K, because K is determined by S and the fixed weights.

Every original record after time k survives. At its replay it faces
a subset of its original predecessors. Removing cheaper competitors
preserves greedy acceptance. Thus all these records count again,
even though some sampled elements may now arrive later. Taking
expectations proves the inequality.

Iterate conditionally. If stopping is unbounded, truncate after a
fixed number of nodes. The pending potential is dominated by n times
the integrable total node count and tends to zero. Since each leaf
pays at least its potential this proves the lower bound. The argument
also allows splitting direct sums for free, by additivity of A.

## A matching upper bound

Put f(p) = E r(Sₚ) for independent p-sampling. Then

    A = ∫₀¹ f(p) dp/p.

Indeed the integral of the probability of size i divided by p
is 1/i for i positive, by the beta integral. The empty set has rank
zero.

Keep taking fair samples down the first child until empty. Use one
terminal solve for the survivors at each step on the way back up.
A survivor's own coin was irrelevant to survival, and the sampled
survivors form a basis of the sample. Thus the mean terminal volume
is exactly

    2 Σ_{j≥1} f(2⁻ʲ) ≤ 2A/ln 2,

by integrating on the disjoint intervals [2⁻ʲ,2¹⁻ʲ]. The expected
total size down the first-child chain is 2n. Empty nodes stop, so
the expected node count is finite.

**Implementing the comparison bound.** Once the sample solution is
known, the [usual filter](FILTER_RESIDUAL.md) costs expected linear
comparisons in the current size m. For a survivor leaf of size v
larger than the original rank r, partition by repeated selection into
successive price blocks of at most r. Contract all earlier blocks
when solving each block. This preserves greedy decisions and costs
at most O(v²/r) extra comparisons even selecting one block at a time.
This is an implementation of the leaf, separate from the volume game.

If m ≤ r there is no partition cost. Otherwise expose the fair coins
in cheap-first order, looking only at survivors. Each such coin is
fresh at exposure. A head raises sampled rank, so v is bounded by the
waiting time for r heads, extending with independent coins if needed.
That time has mean 2r and variance 2r. Hence conditional expected
partition cost is O(r) ≤ O(m). Summation gives the claimed O(n)
overhead. The exact calls cost at most the volume times R(r) in
expectation. As usual an arbitrarily small per-label slack in the
infimum can be absorbed by the overhead.

## Why a count of bases appears

Here are elementary proofs of the two estimates. Logs are natural.
Remove loops for this calculation.

**Upper bound on A.** Peel off a nonempty set of smallest rank
fraction, contract it and repeat, always in the current minor. Take
an inclusion-maximal minimiser. Each set is a flat, so no loops
appear. Write mᵢ,dᵢ for the layer sizes and rank increments. The
fractions dᵢ/mᵢ are nondecreasing, since a lower next fraction would
make the union a better choice at the previous step.

For a p-sample, bound its rank by the full rank of the initial
layers with fraction ≤ p plus its sampled size in the remaining
layers. Thus f(p) ≤ Σ min(dᵢ,p mᵢ). Integration gives

    A ≤ r + Σ dᵢ ln(mᵢ/dᵢ).

Within a layer of size m and rank d, the closure of j independent
labels has size at most jm/d by minimality. Counting ordered choices
of a basis and dividing by d! gives at least (m/d)^d bases. Layer
bases concatenate into distinct global bases, proving A ≤ r + ln b.

**Lower bound on A.** Let wₓ be the membership probabilities of a
uniform random basis. Its entropy satisfies

    ln b ≤ Σ h(wₓ) ≤ Σ wₓ ln(1/wₓ) + r,

by subadditivity, using −(1−w) ln(1−w) ≤ w. For the closure C of
a p-sample we have

    Σ min(p,wₓ) ≤ r(C) + p |E − C|.

Indeed the expected number of members of an independent reference
basis inside C is at most r(C), taking the reference independently.
The expected outside size is (1−p) f'(p). Differentiate the multilinear
expectation one coordinate at a time. A coordinate contributes its
probability of raising rank over the other coins, and being outside
the closure additionally requires its own coin to be off.

Take expectations, divide by p and integrate. The left side gives
r + Σ wₓ ln(1/wₓ). The right side gives A + ∫₀¹ f(p) dp ≤ A + r
by integration by parts. Hence ln b ≤ A + r, as required.

## What remains

For a uniform matroid A = r(1 + Hₙ − Hᵣ), and ordinary selection
sidesteps the entire volume barrier. The [short-list criterion](../repair/RANK_LIST.md)
asks for a way to capture even a constant fraction of the winners
in O(r) candidates. The calculation above identifies which matroids
already have an O(r) bill by ordinary sampling. At half rank the bill
is always linear in labels, but the terminal rate is still unknown.

[Lean](../../LinearMatroid/ArrivalVolume.lean) checks the replay
implication and tally for arbitrary predecessor subsets and the
pointwise closure inequality in integer units. The probability,
integral, entropy and algorithmic arguments are written proofs.
[Exact enumeration](../../scripts/check_arrival_volume.py) checks
the split inequality by averaging over every sample at each size
in 11,664 order and size cases, and checks the basis estimates
numerically on all restrictions of the examples.
