# Exact recovery from few disjoint sensitive swaps

Fix one comparison transcript P on n ≥ 1 labels. As in
[swap pivots](SWAP_PIVOTS.md), A counts the largest collection of
disjoint sensitive adjacent swaps in any one extension, and K counts
the largest direct sum of parallel pairs exposed at one frontier.
Put

    B = A log₂(2+K),    H = 1 + log* n,    L = H log₂(2H).

**Theorem (written proof).** For any fixed 0 < t < 1/2, exact minimum
basis on every extension costs in expectation

    O_t(n + n^(1−t) B^t L^(1−t))

additional comparisons. Structural computation is free. We can take
the minimum with O(nL) and [O(n log₂(2+K))](FRONTIER_REPAIR.md).

For instance if A ≤ n/log₂(2+n), even with large K, we obtain
O(n L^0.51) by taking t = 0.49. For any fixed δ > 0 we get **linear**
cost if B ≤ n/L^(1+δ), by setting t = 1/(2+δ). The same conclusion
holds given this last bound in expectation after a linear expected
preparation, by concavity. We only need the guarantee once.

The previously sufficient condition B = O(n) on **every required
minor** still works by prediction and repair. We have not proved that
B = O(n) on a single transcript suffices for linear cost. Nor do we
know a general preparation meeting either criterion.

## Lifting the entire pivot list

Use the recursive objects of [frontier repair](FRONTIER_REPAIR.md).
A is measured on elements. It cannot increase under strengthening,
restriction to an ideal (append the complement), or simultaneous
reversal and duality (the selected set complements). Thus it bounds
every grouped call made there, including calls on synthetic orders.

At a call consider the pivot list of section 3 of that proof. Write
R for the strict packet order obtained by closing the starting order
with the projected fundamental arcs of the basis under consideration.
Choose a surviving source xᵢ for each successive pivot zᵢ. We have
xᵢ <ᴿ zᵢ, but xⱼ is never strictly below zᵢ for j > i. The removal
rule gives exactly this much. It allows xⱼ = zᵢ.

Split into two subsequences avoiding even equality backwards.
Process from the end. Sources are distinct, so at most one list
already contains zᵢ as a source. Prepend the current pair to the
other list.

For each pivot arc choose a generating path in R. Some step must
be absent from the starting packet order, since the pivot arc is
absent even from the learned order. Lift that step to an element
exchange missing from the starting element order. In the element
order augmented by fundamental arcs, a weak path from a later
lifted source to an earlier lifted target would project to a weak
packet path. Prepending and appending the unused parts of the two
generating paths would violate the subsequence property. Thus the
[packing argument](SWAP_PIVOTS.md) applies to each subsequence,
giving at most A members each. The whole list has length at most 2A.

[Lean](../../LinearMatroid/PacketSwaps.lean) checks the split and
the deduction of this length bound given the lift, its projection
property and a cap on element packs. The construction of the lift
and the comparison analysis below are written arguments.

## Local comparison bill

A call has u incoming keys, V elements, d = ⌈V/u⌉ and N ≤ 2u
keys after splitting. At hidden cover budget m the menu of frontier
repair now costs

    O(m log₂(2Nd/m) + B) bits.

Indeed only the backwards choices cost log₂(2+K) per pivot, and
there are at most 2A of them. Keep the old 2m bound for sparse masks.

Choose a small constant p > 0 and halve m from N down to at most
p² u/d. Then c ≤ p² u elements lie in the cover. By
[buffered search](BUFFERED_PRICES.md) the local cost including
the filters, excluding children, is in expectation at most

    O_p(u log₂²(2d) + d B).

There are O_p(log₂(2d)) passes. For the B term sum N/m, which
grows at least geometrically and is O_p(d) in the last pass.
The two samples, two survivor sets and final solve have expected
total key count at most 2pN + 2c/p + 3c ≤ (6p + 3p²)u.

Alternatively stop here and use [hybrid passes](../repair/HYBRID_PASSES.md)
on the incoming keys with zero forecasts and total rank ≤ V. This
costs O(u L log₂²(2d)) since u ≤ V ≤ n. Choose the terminal solver
when d B exceeds u L log₂²(2d), using the original B throughout.
Thus the surcharge over O_p(u log₂²(2d)) is at most a constant times

    min(d B, u L log₂²(2d))
    ≤ (d B)^t (u L log₂²(2d))^(1−t).

## Summation

Choose η = (1−2t)/2 and α = 1−2t−η > 0. Since d ≤ 2n/u and
log₂²(4n/u) = O_t((n/u)^η), the entire local bill is bounded by
a constant depending on p,t times

    (n + B^t L^(1−t) n^(1−t)) (u/n)^α.

For the surcharge use t+η+α = 1−t. For the first term use
1−η ≥ α. By concavity the expected sum of child u^α charges
is at most

    5^(1−α) (6p + 3p²)^α u^α.

Fix p small enough that the coefficient is below one half.
Sum over entered calls by depth as in frontier repair section 7.
The expected number of calls is finite and the root gives the
claimed bound. The constants deteriorate as t approaches 1/2.
