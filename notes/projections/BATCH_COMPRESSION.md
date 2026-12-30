# Shrink failures before contracting them

[Reinserting a missed label](BATCH_INSERTION.md) charges failures to winners one level down and isolates a sufficient moment bound on retry indices.

In [batch rebuilding](BATCH_REBUILD.md) we paid for every failed
label. A second pass can replace the failures by a smaller set
**without giving up any of the guaranteed decrease**. It matters
which labels we let that pass use as witnesses.

## The second pass

Keep the notation of the batch proof. Over a fixed contraction,
T is a sorted row basis or spanning set, V the active outsiders,
P(y) the rows cheaper than y. Greedy on T and V elects d outsiders
G. A recursive call covers a q-sample with seeds H. Hold H fixed
and collect all failures

    L = {y in V : y outside cl(H ∪ P(y))},     b = |G ∩ L|.

Take an independent public random permutation of the current array.
Start Z empty. For each y in L add y to Z if it escapes cl(Z ∪ P(y)).
Use one row threshold as usual. **Leave H out of this test.**

On stop return H ∪ Z. On retry contract Z, solve V−Z in that
contraction and return Z plus the new solution. It is harmless to
leave L−Z active. Indeed every member y of L is now spanned by
Z and P(y), so none of them can win on retry. Other old losers
still lose by contraction. Thus the new winner count d' satisfies

    d' ≤ d−b,              a := d−d' ≥ b.

On stop Z covers L and H covers the rest. On retry restoring Z
restores coverage. This proof works for **any** compression that
covers L on its own. The permutation only affects size.

## A smaller factor when the batch has few local wins

Let r be the number of outsiders elected on T and L alone. Count
it before contracting Z. The following condition is sufficient,
for fixed A, at each fresh trial of the benchmark including all
its descendants, conditional on the input to that trial.

    E r ≤ A E a.                                                (1)

For example it suffices if r ≤ A b. Neither number is supplied to
the algorithm. With ℓ = ceil(log₂(2n)), J = ceil(log₂(2ℓ)), put
t = ceil(log₂(J+1)), s = 2^ceil(log₂(t+1)), k = log₂ s.

**Result.** In the [menu theorem](BATCH_REBUILD.md#result) we can
replace F by 1+k for benchmarks satisfying (1) on their sampled
releases. The factor goes from order log J to order log log J.
Without (1) the original guarantee still applies since |Z| ≤ |L|.
In particular the example at the end of the batch proof now pays
exactly one seed on an empty sample, regardless of its size, and
none on a nonempty sample. There all the cheap rows are already
available at every outsider.

**Proof.** Fix L. At position i in its induced random order, a
hit must be a winner on the first i labels against T by the
[prefix lemma](PREFIX_REBUILD.md#the-local-problem). Condition on
the unordered prefix. At most r members win by restriction
monotonicity, and the last member is uniform. The hit probability
is at most min(1,r/i). The first r positions cost at most r,
each doubling through sr costs at most r, and later positions
cost at most 1/s each. The zero case has no hits. Hence

    E[|Z| given L] ≤ (1+k)r + |L|/s.

By [the tilted batch bound](BATCH_REBUILD.md#a-bound-on-the-batch-that-depends-on-its-true-winners)
at q = 1/32, using (1), b ≤ a and s ≥ t+1,

    E |Z| ≤ ((1+k)A + 3/q) E a + (3/q) 2^(−t) d.

Apply the geometric retry calculation with progress a and this
coefficient. Explicitly, let c = (1+k)A + 3/q, δ = (3/q)2^(−t).
If sample children cost at most f times their count in expectation
with f ≥ 2c, a bound (f+2δ)d for this level reproduces itself since

    c E a + δd + fd/2 + (f+2δ)(d−E a)/2 ≤ (f+2δ)d.

Truncate retries with zero terminal charge and take increasing
limits of the incurred charges to justify the recursion. Use (1)
for the original trial law throughout, with all deeper sample calls
untruncated. Start at f = 2c and add 2Jδ = O(1) in total.

The public arrays are unchanged. The extra pass doubles the visit
and cutoff budgets at most, and at most doubles the genuine
discounted hits since |Z| ≤ |L| in each trial. The common learner,
validation and release amplification therefore need no new
estimates. All bounds count weight comparisons only.

## Why not start the second scan with H?

It would give a very appealing record estimate. After contracting H
the outsider winner count on L is at most b. Indeed all members of
V−L are covered by H and their cheaper rows, so they can be removed
without changing greedy after that contraction. But on retry H is
discarded. Even **exact sample winners** can make the decrease a
vanishing fraction of b.

Use binary unit rows e₁,…,eₖ,z₁,…,zₖ. Take outsiders

    gᵢ = zᵢ,   hᵢ = zᵢ + eᵢ,   xᵢ = hᵢ + zᵢ₊₁  (i < k for x).

Order them as all g, then e₁,x₁,e₂,x₂,…,eₖ, then all h, then
all z rows. Sample just the h. They all win in the sample, while
the full outsider winners are the g. Every g and x fails against
H. At xᵢ the row eᵢ₊₁ is still unavailable.

Scan the x first with H available. Each xᵢ adds the missing
direction zᵢ₊₁ over H, even in arbitrary order among the x.
Of the g only g₁ is then added. Contract these k additions and
discard H. The g₂,…,gₖ still win because each contracted x has
its own e coordinate. Thus a = 1 although b = k. With many
parallel copies of each x the same effect occurs with high
probability in random scan order conditional on sampling just
the h. Indeed before any g appears we see every x type with
probability tending to one for fixed k. This refutes a local
progress inequality. The conditioning can be rare.

## Even averaging over the sample does not imply (1)

For the unassisted scan take unit rows u₀,…,uₖ,e₁,…,eₖ and
outsiders gᵢ = uᵢ for i = 0,…,k and xᵢ = u₀ + uᵢ + eᵢ for
i = 1,…,k. Order g₁,…,gₖ, all e, g₀, all x, all u. Sample g₁,…,gₖ
only. The failures are g₀ and every x. Only g₀ is a full winner
among these, yet all k+1 win locally and are retained in any
scan order. Contracting them leaves g₁,…,gₖ independent at
their arrival, so a = b = 1.

Now give each of g₁,…,gₖ exactly N parallel copies at the same
place in the order. Sample independently at any fixed q in (0,1)
and use the exact sample winners. Let D be the event that all k
types occur in the sample. Conditional on D each has a sampled
representative in H. If any of g₀ or the x is sampled, its first
sampled member also wins and covers the whole remaining family
together with the representatives and the e rows. Here we use
that **g₀ comes after the e rows**. There are then no failures.
Otherwise we get exactly the large batch above. Consequently

    E r ≥ (k+1) Pr(D) (1−q)^(k+1),
    E a ≤ Pr(D) (1−q)^(k+1) + (k+1) k (1−q)^N.

The second term bounds the exceptional event by a union bound
and d = k+1. Taking N = 2k+2 makes E r / E a asymptotic to k+1.
This already applies to the trial just above an exact terminal
solve. Thus (1) cannot hold universally. The expected cost here
is exponentially small compared with d. The example leaves open
a bound on the **sum** of these exceptional costs across depths.

[Lean](../../LinearMatroid/BatchCompression.lean) checks the progress
and stop rules and an arithmetic envelope. The probabilistic bounds
and reduction above are written proofs. The [binary checks](../../scripts/check_batch_compression.py)
exercise both families and enumerate samples and second scans on
small instances.
