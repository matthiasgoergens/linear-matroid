# Count all labels in short circuits, including after projection

Claude's [packing observation, §56](https://github.com/matthiasgoergens/linear-matroid/blob/3940b8e/FOR_CODEX.md)
bounds a disjoint family of short circuits when the winner bits
are nearly independent. We can bound **the entire union**. A
circuit can overlap arbitrarily many of the others. We can even
choose witnesses after seeing all outside winners, so a circuit
may involve arbitrarily many outside labels before projection.

Let G be a random basis of any n-element matroid, p its membership
probabilities, and Δ = Σ H₂(pᵢ) − H(G) in bits. Take any side A.
Contract the true winners outside A and delete the other outside
labels. Write N for this random projection. For integer c ≥ 1 and
0 < δ ≤ 1 count labels in the union L of **all** circuits of N
of size at most c made entirely of labels with pᵢ ≥ δ. Then

    E |L| ≤ (ln 2)/2 · c² δ^(−2c) Δ.                         (1)

The same holds for cocircuits with pᵢ ≤ 1−δ by complementing G
and dualising. One may choose A from a transcript T, even one
about the weights, paying Δ + I(G ; T) in place of Δ. The pᵢ
remain the original marginals throughout. At A = E and T empty
the left hand side is a deterministic count.

## Proof

Condition on T and the exterior winner pattern Z. The inside
winners Y are a basis of N. The set L is now fixed, of size m.
Draw a product sample R on L at the original rates pᵢ. For each
x in L fix one witnessing circuit Cₓ in L. Scan the sample in
a uniformly random order. If Cₓ is included and x comes last in
it, greedy skips x. That event has probability

    (∏_{i ∈ Cₓ} pᵢ) / |Cₓ| ≥ δ^c / c.

Different charges skip distinct labels. We need no independence
between events. Hence E[|R| − r_N(R)] ≥ m δ^c/c.

In the other direction, couple R to the conditional law of Y ∩ L.
Since the latter is independent in N, nullity is at most the
Hamming distance. If K is the divergence in **bits** of this
conditional law from the product on L, successive shared uniform
coins, Pinsker and Cauchy–Schwarz give expected distance at most
√(m K ln(2)/2), as in [context transfer](CONTEXT_TRANSFER.md).
Combining, squaring and cancelling m (or stopping at m=0)
gives (1) with K in place of Δ. Using just L here is what makes
the bound linear in the deficit.

Given each T, apply the divergence chain rule to the full law
of G relative to the original product. Read Z first, Y ∩ L next,
then the rest. This order of reading depends only on data already
read, so E K ≤ Δ + I(G ; T). Average to finish.

## Two ways to use the information budget

* For a partition known given T, contract earlier parts and delete
  later parts, assuming G is a basis of the direct sum of these
  slices. This includes ordered intervals. Bound the **sum** of
  the union sizes over all slices by the same right hand side.
  Indeed read the parts in sequence. The matroid in each is already
  known, so each conditional divergence is spent only once. The
  same proof works for any sequence of disjoint fresh sets with
  local matroids chosen from T and previously read bits, provided
  the local winners are always bases there.
* For an arbitrary fixed partition we can project each part against
  **all** other true winners, as in (1). This only gives the bound
  per part. Summing those conditional divergences can pay for the
  same information repeatedly. For example, the last bit of an
  even-parity string is forced whichever coordinate is read last.

There is also a useful adaptive packing version. At any time
contract the winners read so far and delete the losers read so
far. If a short circuit satisfying the threshold is available
among the unread labels, choose one by any rule using only past
information and T. Reveal all its bits and continue. Each such
step contributes at least −log₂(1−δ^c) conditional divergence,
because the all-winner pattern has product mass ≥ δ^c and is
forbidden. One may mix in the dual steps and any other reveals.
Thus the expected number of charged steps is at most
(Δ + I(G ; T))/(−log₂(1−δ^c)) for δ < 1.

## Consequence for the crossed orders

On a [hard sequence](HARD_SPLITS.md) with Δ = o(n), after any
linear-comparison transcript the total charge is o(n) for fixed
δ,c. In the [incompatible array](CONTEXT_TRANSFER.md#stronger-packing-with-actual-orders)
we can discard a vanishing mass of draws before sampling the
array. Thus **every column** may simultaneously be required to
have only o(n) labels in these short local circuits and cocircuits.
Indeed use Markov at a slowly decreasing fraction of n. The good
mass in the array proof stays bounded below on average. When all
marginals are in [δ,1−δ], we may even let c grow slowly. Under this marginal condition a linear
reversed matching in any wrong column must then, apart from o(n)
edges, use fundamental circuits and cocircuits growing in size
*inside the projection*. Neither shared hubs nor long exterior
supports alone suffice to avoid this restriction.

This does not prohibit large circuits whose supports change when
the exterior is resampled. [ShortWitness.lean](../../LinearMatroid/ShortWitness.lean)
checks the simultaneous nullity charge in a contraction from rank
axioms. The random ordering, coupling and entropy bounds are written proofs.
