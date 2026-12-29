# Recurse on the marked keys too

[Projection on ideals](IDEAL_DROPS.md#consequence-for-freezing)
allows legal D throughout and removes the frozen keys for free.

In [sparse packet repair](SPARSE_PACKETS.md) we paid full price for
every key left by the two filters. But the forecast is still good on
the remaining problem. We can run both filters again there, provided
we reduce the packet size in time for the last few rounds.

**Theorem (written proof).** Let f be a known submodular function on
n ≥ 1 keys. A public partial order P constrains their hidden strict
order. On every extension of P, at most r greedy increments differ
from a public forecast y. Let D ≥ 1 bound the number of strict drops
of any one marginal along any chain of sets avoiding its key. Set

    H = 1 + log* n,     L = ⌈H log₂²(2HD)⌉.

We can recover the exact increments with expected comparison cost

    O(n log₂(2D) + r L log₂²(2L))

on each input. The algorithm need not know r. In particular for fixed
D, r = O(n / (H log₂⁴(2H))) suffices for linear comparisons. The older
bound had a factor 16^⌈√(log₂ L)⌉ in place of log₂²(2L).

## Three children

At a node of size u choose an integer cap b and sample at rate 1/b.
Run the two [signed filters](SIGNED_JUMPS.md#1-test-one-key-inside-a-packet)
without retries. Each uses one recursive call on sampled packets split
at b. After both return, use the union J of marks and the final
comparison transcript to move frozen keys immediately before their
earliest successor in J, putting any leftover keys last. Drop this
suffix. Split each remaining packet at b and make **a third recursive
call**. Recover each active increment by summing its pieces and
subtracting the known frozen increments. The
[swap argument](SIGNED_JUMPS.md#3-from-two-filters-to-exact-repair)
shows why regrouping preserves the true answer.

For all three calls give each piece its owner's comparison key with
public ties, the sum of its forecasts and the
[inherited precedence constraints](SPARSE_PACKETS.md#why-the-sample-inherits-the-full-guarantee).
For the third call use the strengthened poset including the comparisons
that assigned frozen keys. Every covered key still has the same earliest
active successor under these constraints. Expansion of any legal piece
order followed by the omitted suffix in topological order respects P.
Thus every wrong piece contains a wrong key on this expansion. Each
child separately inherits r, including when the wrong keys vary across
extensions. In the reverse filter negate forecasts along with increments.

The first two children each have expected size at most 2u/b. The last
has size at most |J| + u/b, with E|J| ≤ 2rb by the own-coin estimate.
These bounds hold conditional on entering the node. All children have
at most u keys, and a parent drop bound d becomes at most bd. Local
expected cost excluding the children is O(u log₂(2+bd)). Empty tasks
are free. Stop at a fixed depth and use the unconditional
[signed jumps theorem](SIGNED_JUMPS.md) there. This proves correctness
by induction even for samples that fail to shrink.

## Why the caps go up and then down

A large b shrinks the part of the bill proportional to u, but generates
up to 2rb expected marked keys. Starting large would also overcharge
the first row tests. Increase b rapidly after the first few cheap
rounds. On the way down keep the next cap at least proportional to
the square root of this one, so the next round can absorb the marks.

For log₂ L < 4 use the unconditional solver directly. Otherwise take
t = 16^a the largest such power with 4t ≤ log₂ L. Put h = 5a + 64.
At depths i = 0,...,h−1 use

    eᵢ = min(16^i, t, 2^(h−1−i)),    sᵢ = 2^eᵢ,    bᵢ = 128 sᵢ.

Set eₕ = 1 and sₕ = 2. Then sᵢ ≤ sᵢ₊₁². The 64 indices starting
at a have eᵢ = t, so Σ eᵢ ≥ 64t > log₂ L. The two geometric tails
give Σ eᵢ = O(t). Finally

    3^h = 3^64 · 243^a ≤ 3^64 t².

The constants are chosen for a short proof.

## Volume invariant

Let Vᵢ be expected total size at level i. There are at most 3^i
tasks, so with qᵢ = 3^i r we have

    Vᵢ₊₁ ≤ 5Vᵢ/bᵢ + 2bᵢ qᵢ.

Set U₀ = n and Uᵢ₊₁ = 5Uᵢ/bᵢ. Then

    Vᵢ ≤ Uᵢ + 512 sᵢ² qᵢ.

Indeed the extra terms at the next step are at most
(20+256)sᵢ qᵢ ≤ 512 sᵢ₊₁² qᵢ₊₁. At the bottom Uₕ ≤ n/L by
the plateau, so Vₕ = O(n/L + r log₂²(2L)).

Through level i the logarithm of the cumulative cap product is
O(Σ_{j≤i} eⱼ), hence both O(16^i) and O(log₂ L). Charge local
comparisons against the two terms of the invariant separately.

* Uᵢ ≤ n(5/128)^i pays O(n log₂(2D)) in total since 16·5/128 < 1.
* For the slack, sᵢ² ≤ √L and Σ qᵢ ≤ 3^h r. The price per key is
  O(log₂(2D) + log₂ L) = O(√L). Thus this part costs
  O(r L log₂²(2L)).

At the leaves the drop bound is at most D times a polynomial in L.
Since log₂ L = O(log₂(2HD)), the unconditional solver charges O(L)
per leaf key. Multiplication by Vₕ finishes the proof.

The same calculation with rise 2^k for fixed k ≥ 1, plateau length
4·2^k and cap multiplier 8·2^k gives exponent (1+1/k)log₂ 3 on
log₂(2L). Take t a power of 2^k. The slack coefficient can be four
times the cap multiplier. Thus any fixed exponent above log₂ 3 works.

## Scope

[TentRepair.lean](../../LinearMatroid/TentRepair.lean) verifies the
displayed schedule's descent, plateau, final scale, copy bound and
volume induction for natural numbers (clear common denominators for
rational volumes). The probabilistic reduction and cost sums are
written proofs. This helps with grouped forecasts whose errors have
arbitrary magnitudes. For ordinary basis membership,
[count repair](../repair/ROOT_REPAIR.md) already needs a weaker
promise. Producing a cheap accurate forecast remains open.
