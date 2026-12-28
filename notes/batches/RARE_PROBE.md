# Failed probes pay for themselves

We can remove a logarithmic factor from [search on unsorted lists](PREFIX_PROBE.md).
There are m ≤ O(n) lists of distinct labels, each with its own target
and desired direction. Safety means at most d entries of the prefix
are on the wrong side of the target. Each of L records forecasts one
prefix per list. For fixed d and ε > 0, with log₂ L = O(m), we can
certify safe prefixes missing at most εm safe forecasts in expectation
on **even the worst record chosen after seeing the output**, using

    O(n + m (1 + log* n))

expected weight comparisons on every order. A miss means stopping
before the forecast. There is no need for a record that is correct
everywhere. All unweighted computations are free.

For m = O(n/(1+log* n)) this is linear. For m = Θ(n) the bound
is O(n (1+log* n)), replacing O(n s log(2+s)) for s = 1+log* n.
The same improvement applies to the [conditional matroid result](PREFIX_PROBE.md#application-to-arbitrary-matroids).
It still requires lists covering enough exchange pairs.

## An adaptive threshold game

Start each list with a cap equal to its length. There are t stages,
each visiting every row once. At each visit there is an unknown
threshold u between zero and the current cap. We can ask if u ≥ q.
We must lower the cap to a value at most u. The thresholds may be
chosen adaptively before their respective visits.

A record is protected if, on every visit, its forecast clipped to
the current cap is at most u. We do not know these records. Include
the all-zero record to keep the total weight positive. To protect
the safe forecasts of *each* record in the list problem include
all variants in which an arbitrary subset of coordinates is set to
zero. In particular the variant blanking exactly the unsafe forecasts
is protected, since the sampled tests use subsets of entries. Let h
be an integer upper bound on log₂ of the expanded record count.
Taking h = m + ⌈log₂ L⌉ suffices.

Give every record weight one. Put B = 2^a for a positive integer a,
and K = Bt. At a visit let W be total weight **at the start**.
Keep that denominator unchanged until the visit ends.

1. Scan positive clipped forecasts from longest down. Choose the
   first length q at which cumulative live weight reaches W/K.
   If it never reaches that much, stop with q = 0.
2. Probe q. On failure delete all records with clipped forecast
   at least q, including ties. Restart step 1 on the survivors.
3. At the first success (zero passes for free), set the cap to q.
   Multiply by B the weight of each surviving record whose clipped
   forecast strictly exceeds q.

No protected record is deleted. Every time a protected record loses
a coordinate for the first time, its weight multiplies by B. Ties
cause no difficulty because the strict upper tail at success weighs
less than W/K.

### One inequality pays for both objectives

If f probes fail and the new total is Z, then

    K Z + f W ≤ K W + B W.                                   (1)

Indeed each failure removes at least W/K and the final boost adds at
most B W/K. Thus log(Z/W) ≤ (B−f)/K in natural units. Across mt
visits the log changes telescope. If F probes fail in total and any
protected record loses r coordinates, final mass is at least B^r.
In particular

    a r + F/K ≤ h + 1 + 2m.                                 (2)

Here we use 1/ln 2 < 2 and allow one extra bit to match the integer
proof. This bound holds simultaneously for every protected record.
Take a large enough constant to make r ≤ εm/2 for m ≥ 1. Since
h = O(m), the number of failed probes is O(mt), and there is at
most one successful probe per visit. This part is deterministic.

[Lean](../../LinearMatroid/RareProbe.lean) verifies (1) from the deleted
mass and boost bounds, and (2) from (1) and the initial and final
mass hypotheses. It uses an integer potential instead of logarithm
inequalities. For i = floor(log₂ W) use

    Φ(W) = K i + floor(K W / 2^i).

This is the minimum over nonnegative indices i of the displayed
expression. Keep the old index when upper bounding Φ(Z). Since
2^i ≤ W < 2^(i+1), (1) gives Φ(Z) + f ≤ Φ(W) + 2B.
The [executable audit](../../scripts/check_rare_probe.py) exercises the scan,
including ties, false positives in the sampled tests and the
joint budget. The search and sampling arguments are written proofs.

## All the set maxima together cost linear comparisons

We can also reduce the total cost of preparing the sampled tests.
Use the [same bucket algorithm](PREFIX_PROBE.md#moving-to-a-denser-sample)
with inverse densities

    D₀ = 1, D₁ = 256, Dᵢ₊₁ = 2^⌈√Dᵢ⌉ for i ≥ 1.

Stop at the first Dᵢ ≥ log₂ n and sort that sample. For i ≥ 1,
Dᵢ₊₁ ≥ Dᵢ² since √x ≥ 2 log₂ x for x ≥ 256. Therefore
Dᵢ₊₂ ≥ 2^Dᵢ and there are t = O(1+log* n) levels.

On the way back use ⌈C·2^i Dᵢ₊₁⌉ buckets per row. As before,
a first isolation failure at level i has probability at most
(d+1)²/(C·2^i) per row, independently of how earlier caps were
chosen in the sense of the unconditional waiting-time bound.
Take C so the expected number of failed rows is at most εm/2.
This single set of failed rows works for all records.

The expected cost of the constant number of batched extrema calls
at level i ≥ 1 is at most

    O((n/Dᵢ) (1 + log₂ Dᵢ + i + √Dᵢ)) = O(n/√Dᵢ).

The sum is O(n). The full level, the initial sort and final
certification each also cost O(n). Every adaptive probe once prepared
takes at most one target comparison. On rows without isolation failure
the final caps pass verification, so (2) plus the failed rows gives
the theorem. Neither part assumes that the worst record is fixed in
advance.

The remaining cost is concentrated in target probes. To reach O(n)
for m = Θ(n) by this route, we would need to avoid visiting every
target at every level or charge those visits to a different budget.

[Blocker subsequences](CLOSURE_SPAN.md#first-blockers-in-arbitrary-lists)
give an exact alternative when blockers have short increasing subsequences.
