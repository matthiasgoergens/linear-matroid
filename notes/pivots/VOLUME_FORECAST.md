# Reuse a mask and pay for the volume of good samples

For an interval I of the unknown price order, contract earlier labels
and restrict to I. Let D be the Hamming distance from a fair independent
subset of I to a closest basis of this minor. Define

    k(I) = −log₂ E[2^(−D)].

One deterministic comparison tree for the matroid sorts every strict
order of n labels with at most

    O(n + Σ_I k(I))

comparisons. Sum over all nonroot nodes of the balanced dyadic tree
of slots, padding on the right to a power of two with empty slots.
The tree receives no advice. Unweighted computation can be enormous.

This strengthens the [reverse forecast](REVERSE_FORECAST.md) on the
same tree. Jensen gives k ≤ E D. Counting just the samples with
D = 0 also gives

    k(I) ≤ |I| − log₂(number of bases in I's minor).

For optimisation, one can stop early and use a separate algorithm
inside each bucket. The point is that even **exponentially rare**
good masks can be useful. We pay for finding one once per phase.

## Why the forecast works with a reused sample

At depth d let K_d be the sum of k over buckets. For a mask S let
D_d(S) sum the corresponding distances. Independence across buckets gives

    E_S 2^(−D_d(S)) = 2^(−K_d).

These costs K_d increase weakly with depth. A union of bases for the
two child minors is a basis for the parent, so splitting can only
increase distance for every mask.

Fix any remaining set T of t labels and fix the mask C outside T.
Let Z be the mean of 2^(−D_d(S)) over all completions on T.
For each x in T, given the bucket indices of T minus x, predict
the first bucket by whose end C and the revealed labels up to that
point span x. Clamp to the first or last bucket as needed.

**If w of these predictions are wrong, then Z ≤ (3/4)^w.**

Indeed scan buckets in order, sample first within each, and compare
the resulting basis with S. Its discrepancy is D_d(S). Contract C
and delete the other labels outside T. By the
[freezing inequality](REVERSE_FORECAST.md#one-mask-accounts-for-every-possible-last-arrival)
the new discrepancy on T is at most D_d(S). A late prediction forces
a winner and an early prediction forces a loser, independently of
all t completion bits. Each wrong prediction therefore prescribes
one bit. The discrepancy D_d(S) is at least the number of violations.
Each prescribed bit gives a factor (1 + 1/2)/2 in the mean upper bound. This proves
the claim. In particular, with F exact completions at least log₂ F
predictions are right, since all exact completions agree on every miss.

## A public decoder and a backwards probability calculation

Give the labels L-bit slot addresses. Choose a uniform reveal permutation.
Divide the step numbers into phases a ≤ t < 2a for powers of two a,
truncating at n. Draw one independent fair full mask per phase.
In forward order at step t use the phase mask on the labels still
to come and the already decoded addresses to predict the full
address as above. Draw a suffix length l with probability 2^(−1−l),
abort for l > L, and overwrite that suffix by l fair bits.
Coarsening the prediction to d bits gives precisely the prediction
at depth d, since bucket end tests coincide.

Fix the desired assignment. Analyse each phase **backwards** starting
with any set T of the appropriate size. Use the largest d ≥ 1 with

    8(K_d + 1) ≤ a,

or depth zero if none qualifies. This choice is only for the proof.
At depth zero there is nothing to predict. Otherwise expose the
phase mask outside T. With probability at least 2^(−K_d−1) we have
Z ≥ 2^(−K_d−1), since Z ≤ 1 and its average is 2^(−K_d).

Now at every backwards step w ≤ (K_d+1)/log₂(4/3) < t/2.
With probability at least half the uniform last label x has a
correct d-bit forecast. Expose its phase mask bit. With probability
at least half the new conditional mean Z is at least the old one,
since the old one is the average of its two children. This maintains
the invariant for the next step. Crucially, testing success for x
used **none of the mask bits inside T**. These conditional probabilities
therefore multiply. The next phase starts with a fresh mask.

The cost in negative log probability of all these successes is
O(n), since the powers a sum to less than 2n. Now run forwards and
request exactly L−d correct suffix bits at every step of this phase.
The earlier labels then carry precisely the addresses used in the
backwards tests. For each level j the phases paying for bit j have
a < 8(K_j+1), hence fewer than 16(K_j+1) steps altogether. Thus the
target mass is at least 2^(−O(n + L + Σ_j K_j)).

For sorting, restrict the mass to legal permutations and use
[weighted insertion](FORECAST_CODE.md#2-use-the-code-without-receiving-it).
For stopping at a fixed level use the expected comparison
[ordered bucket extraction](REVERSE_FORECAST.md#from-mass-to-comparisons)
with the same truncated sum. The decoder uses only finite dyadic
probabilities, and never evaluates a logarithm or an unknown cost.

## A separation on nested quotas

Take n a sufficiently large power of two and p = 1/2 − 1/√log₂ n.
On the first i labels of the true order impose capacity floor(pi).
This defines a family of matroid and order pairs. In a length-m
interval starting after s labels, the minor has prefix quotas

    q(j) = floor(p(s+j)) − floor(ps).

Indeed an earlier basis fills the earlier quota and later quotas
are nondecreasing. The rank r = q(m) differs from pm by less than one.
The old mean distance is at least m/2 − r. Summing over levels with
m ≥ 2√log₂ n gives Ω(n√log n).

For m ≥ 12 reserve the last two positions as selected. In the first
m−2 positions choose r−2 ones, keeping each prefix count at most
its length times (r−2)/(m−2). At least a 1/(m−2) fraction of these
strings work. Rotate after a maximum of the centred partial sums.
Every rotation orbit has size at most m−2 and contains a good string.
The slope is at most p since r ≤ pm+1 and 2p ≤ 1. So all those
prefixes meet q, and the final two steps also fit because q rises
by at most one per step. This gives at least

    binom(m−2,r−2)/(m−2)

bases. The binary entropy estimate for the binomial coefficient,
using 1−H₂(1/2+u) = O(u²), yields

    k(I) = O(log(m+1) + m/log n).

The same bound covers small m by increasing the constant. Summing
over dyadic sizes gives O(n). This separates the two cost estimates.
The underlying nested optimisation problem already has a linear solver.

## Scope

[VolumeForecast.lean](../../LinearMatroid/VolumeForecast.lean) proves
the exact completion bound, the majority step for counts and the
weighted sum bound given the prescribed bits and leaf caps.
[ReverseForecast.lean](../../LinearMatroid/ReverseForecast.lean) proves
the simultaneous discrepancy charge. The connection of these lemmas, phase
argument, comparison compilation and example here are written proofs.
The general linear bound remains open. For instance, singleton loops
at every scale cost a constant per label per level under this estimate,
although optimisation can discard them immediately.

[Hidden rates](BIASED_VOLUME.md) allow each label its own sampling
probability chosen after seeing the order, with one rounding bit
per label across the entire tree.
