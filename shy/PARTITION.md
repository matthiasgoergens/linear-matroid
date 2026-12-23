# From exact ranks to packet maxima

This records the route from [exact bin sampling](BINS.md) to
[arbitrary packets](PACKETS.md). It gives alternatives for bins too large
to sort. All choices below work on a strict order of occurrences.

## Exact order, approximate order and no order

In a bin with x arrivals and k pops, sample ranks congruent to k modulo 4.
Let a be the least positive such rank (1 to 4). Instead of sorting,
produce ordered buckets of maximum size M. Concatenate them in arbitrary
internal order. Cut a first packet of size a, then packets of four,
dropping any incomplete tail from the sample. If x<a take no packet.
Represent each packet by its maximum. Use ceil(k/4) sampled pops.

**Soundness is independent of bucket quality.** If s>0 maxima are at most
t, their disjoint packets contain at least a+4(s−1) cheap arrivals.
So s is at most the number of exact sampled ranks at or below the cheap
count. The [bin inequality](BINS.md) still holds. This proof compares
counts, since individual packet maxima can move down as well as up
relative to their intended ranks.

**Progress uses bucket quality.** The maximum of a packet ending at
position j belongs to the bucket containing j, even if the packet
straddles a cut. Its true rank differs from j by at most M−1.
If z representatives survive, the earliest packet endpoint among them
is at least z−1 strides before the last available endpoint. Lift through
its maximum across the bin. The certificate contains at least

    4z − 3 + (growth mod 4) − (M−1)

items. This holds also for z=0. Use loss zero for empty bins. Summing
gives r−3h−L certificates, with L the sum of bucket losses M−1.
The total recursive length is at most 3n/4 + 15h/4 + L.
For example h ≤ n/64 and L ≤ n/8 give at most 239n/256.
Fixed blocks and regrouping as in [the packet algorithm](PACKETS.md)
can enforce this bin count when necessary.

## Ways to construct the buckets

1. **Exact quantiles.** Split at medians for four levels by deterministic
   linear selection. M ≤ ceil(x/16), so L ≤ n/16. One can also select
   the exact quota of heaviest representatives within each bucket.
   The packet maxima method avoids this second selection.
2. **Fixed random sample.** For x≥64 sort 64 uniformly sampled distinct
   arrivals. Make each pivot a singleton and partition the rest by the
   pivots. For x<64 sort directly. The 65 unsampled gap sizes form a
   uniform weak composition of x−64. A specified gap has probability
   binom(x−s,64)/binom(x,64) ≤ exp(−64s/x) of size at least s.
   The expected maximum gap is bounded by the integral from zero to
   infinity of min(1,65 exp(−64s/x)), or x(1+ln 65)/64.
   The bucket loss is at most this gap maximum, including when it is zero.
   Reject the whole partition if L>n/8. By Markov the rejection
   probability is less than 0.65, giving constant expected attempts.
3. **Adaptive random pivots (Matthias Görgens).** Fix the limit
   ceil(x/16) once per original bin. Split only oversized buckets around
   a uniform random pivot, isolating it. For a fixed item, at least half
   the pivot ranks leave it isolated or in a part of size at most 3/4 of
   the current size. Ten successful splits suffice since (3/4)^10<1/16.
   The expected number of visits is at most twenty. Sum over items.
   Correctness and shrinkage are deterministic. This is partial Quicksort
   with a fixed absolute stopping size, requiring no rejection sampling.
4. **No partition.** Maxima remain sound but offer poor progress in
   arbitrary order. For example put one of the largest x/4 keys in each
   packet of four when x and k are multiples of four. Even the lightest
   winning maximum certifies at most x/4 items by lifting upward.
   The two-sided rank certificates in [PACKETS.md](PACKETS.md) solve
   this problem by changing both the representative and deletion rate.

## Structural observations

A block simulated from empty has output F and deletion stream D. With
incoming Q of size q, run a second fixed-capacity queue on Q, feeding it
each item the first queue deletes and retaining the q heaviest. The union
equals the real heap after each operation. For a pop the global minimum
is the lesser of the first queue's minimum and the second queue's minimum,
with empty second queue interpreted as infinity. Moving the first minimum
to the second and popping there removes precisely that global minimum.
This proves the block identity by induction for canonical words.

The comparison-free bin form describes feasible sets before weights
are known. Block summarisation preserves the optimal output for the given
weights and every incoming collection. The second transformation can
control bin count while the first exposes within-bin symmetry.
Neither construction yields an online soft heap. An online client
could observe intermediate deletions that the regrouping changes.

These alternatives are written derivations. The executable variants
are the original block algorithm and the deterministic rank-12 packets.
