# Knowing where the mistakes are can cost a logarithm

Consider the [random contraction questions](RANDOM_SLOTS.md) on
the uniform matroid of rank n/2 for even n. At time i starting at
zero, the next label must be among the cheapest n/2−i of the n−i
remaining labels to get a yes. All later bits from time n/2 are no.
The input prices are fixed before the independent shuffle.

* In O(n) comparisons we can make O(√(n log n)) expected mistakes.
* If every reported bit must be correct and we can abstain on
  D = o(n) labels in expectation, the optimal worst-input expected
  comparison cost is Θ(n log(n/(D+1))).

Thus even **one exact bit per contraction** costs sorting order.
With the same allowance D of order √(n log n), guessing costs linear
comparisons and marking uncertain bits costs Θ(n log n). This lower
bound does not apply to returning just a subset of the initial optimum.

## Guess with a shared sample

Sort just the last s = floor(n/log₂ n) shuffled labels, capped at n/2.
At time i < n/2 put m = n−i, t = n/2−i. For the current label x
estimate the fraction of the other m−1 labels cheaper than x by the
fraction cheaper in the sample. Say yes when the estimate is strictly
below t/(m−1). This requires at most one comparison against the
sample label at rank ceil(st/(m−1)).

Conditional on the remaining set, x is uniform. Conditional also
on x, the sample is uniform without replacement among the others.
If j of them are cheaper, the estimate has mean j/(m−1) and variance
at most 1/(4s) by nonpositive covariance. At j = t allow error one.
At distance d > 0 from t the error probability is at most

    min(1, (m−1)²/(4sd²)).

Average over j uniform on 0 through m−1. Splitting the sum at
ceil(m/√s) gives O(1/√s) error per question. The sample is shared
across questions, so the sorting cost is paid only once.

## Abstain with ordered buckets

Partition the prices into consecutive buckets of size at most
b = max(1,floor(D)) by recursive median selection in O(n log(2n/b))
comparisons. In the remaining set only one bucket can straddle
the cutoff. Abstain only for a label in such a bucket. Singleton
buckets never straddle. For b ≥ 2 the expected number of abstentions
is at most b times the sum of 1/(n−i) for 0 ≤ i < n/2, hence at most
b ln 2 ≤ D. Here the bucket partition is chosen independently of
the shuffle, so the next remaining label is uniform.

## Why the transcript reveals an approximate sort

Draw independent uniform prices in [0,1]. Fix the shuffle, numbering
labels in that order. Put

    k = floor(min(n^(1/5), (n/(D+1))^(1/4))).

Then k tends to infinity and log k = Θ(log(n/(D+1))). For each
j from 0 through k−1 use the time window

    j n/(4k) ≤ i < j n/(4k) + n/(8k).

Write pᵢ = 1 − n/(2(n−i)). Call time i a probe if its label has
price in [pᵢ−2/k², pᵢ−1/k²]. With probability tending to one the
following all hold.

1. Each window contains at least n/(32k³) probes. The events are
   independent across times with probability 1/k². The binomial
   lower tail and a union bound suffice.
2. At each probe the number of strictly dearer labels remaining
   lies between n/2 and n/2 + 3n/k². Conditional on that price the
   count is binomial on n−i−1 trials. Its mean exceeds n/2 by
   between n/(2k²) and 2n/k² for large n. Hoeffding's inequality
   gives failure probability at most 2 exp(−Ω(n/k⁴)) per time.
3. At least n/40 of the last n/2 labels have prices in [0.37,0.46],
   again by binomial concentration.

The expected abstention budget is over the shuffle and algorithm too.
By Markov the chance of abstaining at least n/(32k³) times is at
most 32Dk³/n ≤ 32/k. Thus with high probability we can name one
answered probe per window. All are yes. We give these k indices
to the decoder as extra advice.

Fix a correct deterministic comparison tree by conditioning on its
coins and shuffle. Every order extending a leaf's comparisons reaches
that leaf. A yes at x therefore forces at least n/2 **known** dearer
labels in the remaining suffix, counting transitive consequences.
Indeed place x as late as possible, putting every incomparable label
before it. This is feasible because the labels other than x that
are not forced after x form a downward closed set containing every
predecessor. Only the known successors remain dearer in this order.

Consequently each named probe misses at most 3n/k² actual dearer
labels in the suffix. Except for at most 3n/k labels in the common
last half, every comparison with a named probe can be decoded by
testing for a known successor. Absence then means cheaper.

The probe prices decrease strictly for large k. On the relevant time
range the magnitude of the derivative of 1−1/(2(1−u)) in u = i/n
lies between 1/2 and 1. The windows have gaps of 1/(8k) in u and
the price perturbations are at most 2/k². The probes therefore
bracket [0.37,0.46] and adjacent prices differ by O(1/k). Even
without their prices, the decoder knows the window bounds. From
the first probe known cheaper than a tail label and the preceding
probe it outputs an interval of length at most 2/k, using the
outer price bounds of those windows. Use an empty interval if
there is no such pair. At least n/80 tail labels land in their
decoded intervals for all sufficiently large n.

## Counting short transcripts

For fixed shuffle and coins, a transcript of length at most L and
the probe advice give at most 2^L n^k possible interval vectors
by the leaf bound. For each fixed vector the probability of at least
n/80 hits is at most 2^n (2/k)^(n/80) by independence and a union
bound over subsets. We do **not** condition the prices on reaching
the transcript. Thus even after averaging over shuffles and coins,
the probability of the required hits with at most L comparisons
tends to zero for L = floor(n log₂(k)/200). Zero-error correctness
holds simultaneously on all orders almost surely since there are
only finitely many. The high-probability events above now force
the claimed expected lower bound, hence also one fixed hard order.

[Lean](../../LinearMatroid/ContractionCost.lean) checks the latest-placement
closure conditions, missing-successor count, bracketing implication
and a threshold error implication. The random sampling, concentration
and transcript count are written arguments.
