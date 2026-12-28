# Predict a whole bucket address by hiding one label

There is a deterministic comparison tree for every n-element matroid
which sorts every strict order with the following pointwise bound.
For each interval I of the true order take the minor contracting
everything earlier and restricting to I. Let h(I) be the expected
minimum Hamming distance of a fair independent subset of I to a
basis in this minor. Write h_m for its average over intervals of
length m. The bound is

    O(n + n Σ_{m=1}^n h_m / m²).                              (1)

This removes the factor log₂(em/h_m) from the summands in
[the earlier bound](FORECAST_CODE.md). For example
h_m = O(m / (log m (log log m)^(1+ε))) at large m now suffices
for linear comparisons, for any fixed ε > 0.

Unweighted computation is free. The tree need not be given the
intervals, their ranks, or a promise. Sorting is stronger than basis
optimisation and cannot always be linear. We can also stop at
unordered buckets.

## One mask accounts for every possible last arrival

Fix any ordered partition of the ground set into buckets, allowing
empty buckets. Give each label x its true bucket index b(x). Write

    H = Σ_buckets I h(I).

Fix any nonempty set T. For each x in T separately imagine that
the bucket indices on T minus x have been revealed. On the complement
of T draw one fair independent mask C. Predict x's bucket as the
first bucket j in which x is spanned by

    C ∪ {y ∈ T − x : b(y) ≤ j}.

If already spanned, predict the first bucket. If never spanned,
predict the last. These forecasts require no knowledge of the
hidden buckets outside T. There is just one change of the span bit.

**Lemma.** The expected number of wrong predictions summed over
all x in T is at most 2H, independently of the number of buckets.
In particular, if x is uniform in T, the failure probability is at
most 2H/|T|.

**Proof.** Complete C by fresh fair coins on T to obtain S. Scan
all labels in bucket order, putting S first inside each bucket.
Call the basis B. In each slice I it takes exactly r_I(S ∩ I)
sampled labels, so

    |B △ S| = Σ_I [ |S ∩ I| + r_I(I) − 2r_I(S ∩ I) ].

Each summand is distance to a closest basis, by extending an
independent subset of maximum size in the sample. Its mean is h(I).

Now delete the nonsampled labels outside T and contract C. Scan T
in the same order, obtaining F. Then

    |F △ (S ∩ T)| ≤ |B △ S|.                                 (2)

Indeed deletion can only admit new winners on the retained labels,
at most one per deleted winner. Those deleted winners were mistakes
against S. Contraction removes C and can only lose further winners
on T. The number of such losses is the rank of C minus the number
of C winners immediately before contraction, at most the number of
then missing C labels. These too were mistakes. Dependent contractions
are allowed.

If we predicted too late, x raises rank even over C and all other
members of T up through its own bucket. Hence x wins in F for
**every** internal tie order. If we predicted too early, x is
spanned before its bucket and loses in F for every tie order.
The direction of error ignores the fresh coin at x. Thus every
wrong prediction contributes an expected half unit to the left of
(2). Summing and averaging proves the lemma. No independence
between the different predictions is needed.

## A reverse count, a forward decoder

Use L-bit addresses for ordered slots, one per label for sorting.
More generally several labels may share a slot. At depth d merge
all slots with the same first d bits and let H_d be the sum of
h over these buckets. H_d is nondecreasing. Indeed on splitting a
slice, the rank and size terms add, while the sum of the two sample
ranks can only fall by diminishing returns. The second child contracts
the whole first child instead of just its sampled part.

We construct a public probability distribution on assignments of
addresses, using only the matroid and L. Choose a uniform reveal
permutation. At each arrival x use the already revealed addresses
and a fresh fair mask on the still future labels to forecast an
L-bit address as above. Draw a nonnegative suffix length l with
probability 2^(−1−l), then overwrite the last l bits by fair bits.
Lengths above L may simply abort. This is a subprobability
distribution. It can be tabulated by finite enumeration.

For any target assignment the mass it receives is at least

    2^(−2n − 8 Σ_{d=1}^L H_d).                                (3)

To see this, generate the permutation **backwards**. When t labels
remain in T, let d_t be the greatest depth with 4H_d ≤ t, defaulting
to zero. This is only for analysis. Choose x uniformly from T as the
last arrival of this set, and draw the decoder's mask on the complement
of T. Test the forecast using the target addresses on T minus x.

The high d bits of the fine forecast are exactly the forecast on
the coarse buckets. At a coarse right boundary the span test sees
the very same set. The lemma at d_t therefore gives probability
at least 1/2 of matching the required prefix, even conditional on
all the backwards choices so far. At depth zero the prefix is empty.
With probability at least 2^(−n) every one of these tests passes.

For such a permutation and masks, run the decoder forwards and ask
for suffix length L−d_t at step t and the correct suffix contents.
This costs 1+2(L−d_t) bits of negative log probability. Inductively
the decoder has precisely the earlier target addresses used in the
backwards test. At depth d we pay a suffix bit only for t < 4H_d.
Thus Σ_t (L−d_t) ≤ 4 Σ_d H_d, proving (3). The permutation never
needs to be transmitted. The order of explanation is important:
a forward random reveal can have expensive rare histories.

## From mass to comparisons

For sorting take N the smallest power of two at least n > 0. Use
2N slots and average over the N offsets at which we start the true
order, from 0 to N−1. For each offset keep only assignments bijective
onto its n consecutive slots, interpreting them as permutations.
At a dyadic slot width m, there are at most two truncated boundary
pieces costing at most 2m total. For m ≤ n a specified length-m
interval appears as a full piece with probability at most 1/m.
Hence there is an offset with

    Σ_d H_d = O(n + n Σ_{m dyadic ≤ n} h_m/m).

Mixing offsets costs at most log₂ N extra bits. To replace the
dyadic sum by (1), put A_m = (n−m+1)h_m, the sum over all intervals.
For each m ≥ 2, splitting each interval after j labels gives
A_m ≤ A_j + A_{m−j} by subadditivity. The quantity actually charged
above is A_m/m. Average over j from 1 through m−1, giving
A_m/m ≤ 2 Σ_{j<m} A_j / (m(m−1)). Sum over dyadic m and exchange
the sums. The coefficient of A_j is O(1/j²). The m = 1 term is
O(n).

Use the [weighted insertion tree](FORECAST_CODE.md#2-use-the-code-without-receiving-it)
on this mixture of permutation masses. Each failed weighted median
slot probe at least halves the remaining mass, and each successful
probe inserts a label. This proves the deterministic bound. The
random decoder is used solely to design the tree.

**Stopping early.** For 2^L equal-size buckets, allowing a shorter
last bucket and unused trailing buckets, (3) gives a comparison cost
O(n + Σ_d H_d) to learn the buckets alone. Use the zero-deletion
[ordered bucket menu](../entropy/BUCKET_ADVICE.md#from-priors-to-menus) for
all legal assignments of mass at least 2^(−B), at most 2^B of them.
Try B = n, 2n, 4n, ... . At each budget use a fixed number of fresh
capped trials, enough to reduce failure on promise below 1/4.
Accept only certified outputs covering every label. Cost per budget
is O(B), and the geometric tail after reaching the true negative
log mass gives the stated expected bound. To recover exact boundaries
from certified buckets of size at most the requested size, split at
the multiples of that size by linear selection. There is at most one
internal boundary per output bucket. In particular the cost is
O(n + L H_L) in expectation, irrespective of the internal orders.
No claim of deterministic bucket extraction is needed here.

## A gap between the two estimates

Take n large. Set aside a contiguous tail of floor(n/log₂ n) loops
and on the remaining labels use the nested matroid with capacity
ceil(i/2) on each prefix of length i in the actual order. This
specifies one family of inputs, not the order given to the algorithm.
Any length-m interval in the nested part has alternating prefix
capacities floor(j/2) or ceil(j/2) after contracting earlier labels.
Indeed the earlier prefix fills its quota, and the rank increment
on a prefix is the difference of the two quotas.

For a fair sample in such an interval its nullity is the largest
positive prefix excess above quota. Removing each excess as it first
appears attains this bound. Its mean is O(√m) by the L² maximal
inequality for the centred coin walk. The expected rank deficit is
within one of this, since the expected sample size is m/2. Loops
contribute 1/2 each. Thus the averaged h_m is O(√m + m/log n)
(the expected number of tail labels is O(m/log n), using the total
tail size for m > n/2). Formula (1) gives O(n).

For n^(1/3) ≤ m ≤ n^(2/3), intervals wholly inside the loop tail
give h_m = Ω(m/log n). Consequently the previous expression with
F_m(h_m) in place of h_m costs Ω(n log log n). This separates the
two estimates only. The loops themselves are easy to recognise.

## Checks and scope

[ReverseForecast.lean](../../LinearMatroid/ReverseForecast.lean) proves
(2), the simultaneous charge to the scan and the suffix count for
scaled integer deficits. Averaging, the random decoder mass and the
tree construction in this note are written arguments.
Run `python3 -B scripts/check_reverse_forecast.py` to enumerate all orders
of three five-label matroids, all masks and all remaining sets,
evaluate the decoder mass by dynamic programming and run the
compiled insertion tree on every order.

The [survivor reduction](../sampling/FILTER_RESIDUAL.md) controls one level of
this sum. To obtain a general linear algorithm by compression we
would need control across levels or a way to stop and exploit the
pieces where the forecast becomes expensive.

[Pruned forecasts](PRUNED_FORECAST.md) allow different leaves to stop
at different levels, charging for the depth assignment.

[Reusing a mask across a phase](VOLUME_FORECAST.md) replaces the
mean distance by a smaller cost controlled by the number of bases.
