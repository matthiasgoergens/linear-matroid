# How often can a sparse release see small rank constraints?

In an arbitrary matroid, if every small set has nullity at most
one part in D, its contribution to a random release can fall as a
**high power** of the sampling rate. The estimate is simultaneous
over all small sets, even ones chosen after seeing the sample.
It applies separately in the dual. This gives rank conditions for
both large-block tests in [the heterogeneous decoder](WEIGHTED_GAP.md).

[Middle cuts](MIDDLE_CUTS.md) isolates what remains when the middle
slack hypothesis is dropped. The proposed bounds there are open.

## A local estimate without any order assumptions

Take a matroid on g labels, integer q ≥ 2 and reservations
1 ≤ pᵢ ≤ q−1. Put d(U) = |U|−r(U). For a sample S define

    H(S) = max over |U| ≤ b of [q d(U) − Σ_{i ∈ U−S} (q−pᵢ)].

This is the largest excess over q r(U) if every sampled label asks
for q copies and every other label keeps its reservation. It is
nonnegative by the empty set. Suppose for some integer k ≥ 1

    (k+1) q d(U) ≤ |U|     whenever |U| ≤ b.                       (1)

Put m = floor(b/4), assumed ≥ k. For independent sampling at rate δ,

    𝔼 H(S) ≤ qg (δg/(m−k+1))^k.                                  (2)

No feasibility elsewhere, independence of the different rank tests
or bound on the number of flats is required.

**Proof.** First use a sample of fixed size j ≤ m. If H > 0 every
maximizer U has |U−S| < q d(U) ≤ |U|/2, hence |U| < 2j. The union
of any two fits under b. The score is supermodular, so intersection
and union both maximize. There is a smallest maximizer U₀.

Write u = |U₀−S| and s = |U₀ ∩ S|. We have

    (k+1) q d(U₀) ≤ s+u,       H+u ≤ q d(U₀),       s ≥ kH.

Removing any one of these s sampled members lowers H by at least
one. Every former maximizer loses an integer unit or more and all
other scores can only decrease. Thus, including the H = 0 case,

    Σ_{i ∈ S} H(S−i) ≤ (j−k) H(S).

In particular H vanishes for j < k. Write Aⱼ for the fixed-size
mean. Uniform deletion gives j Aⱼ₋₁ ≤ (j−k) Aⱼ. With (j)ₖ the
falling factorial this gives Aⱼ ≤ qg (j)ₖ/(m)ₖ for j ≤ m. For
j > m it holds by the trivial bound. Finally the binomial sample
size J satisfies 𝔼 (J)ₖ = (g)ₖ δ^k by counting ordered tuples.
This proves (2).

[Lean](../../LinearMatroid/LocalOverload.lean) checks the common
maximizer argument given admissibility and supermodularity, the
one-unit loss, the witness size inequality and telescoping of the
layer recurrence after clearing a common denominator.

## Distance to a uniform release

Now let p be a sum of q bases. Use the actual q-copy release on S,
with counts c. Compare with z, which freezes the same exterior and
fills p(S) units on the cheapest sampled labels, capacity q each.
Suppose

    q r(U) − p(U) ≥ q |S|      for b < |U| < g−b.                (3)

Then for **every internal order**,

    ‖c−z‖₁ ≤ 2 max(H(S), H*(S)),                                 (4)

where H* uses dual rank and reservations q−pᵢ. Indeed the maximum
excess z(U)−q r(U) over all sets is bounded by the right-hand
maximum. Small U use H, large U use H* on their complements by
equality of the total masses, and the middle sets use (3).

To see why one maximum suffices, work in the union of q copies of
the parallel extension. Let B be the exterior reservations and
T the first p(S) released clones. By the matroid union rank formula
the nullity of B ∪ T equals max_U [z(U)−q r(U)]. For fixed support
take all available clones there, and labels with zero count can
only increase the rank term. Since B is independent, this nullity
is exactly the number of clones missed in T by greedy after
contracting B. The same number are replaced outside T. This proves
(4), in fact with equality using the actual maximum excess.

Even without (3), (2) controls every small and co-small obstruction
to **any** proposed vector with the same exterior, bounds and total.
Only the conversion to a uniform answer needs the middle cuts.

## Replacing the sampling tests

Use the notation of [the more general test](WEIGHTED_GAP.md#a-more-general-test)
including F and the fixed q. Keep its small-block algorithm hypothesis
and strict feasibility. For every strict block of size g > F³ take
b = floor(αg) with fixed 0 < α < 1/2. Assume

* (1) in both orientations with k = 64,
* q r(U) − p(U) ≥ 2qg/F for b < |U| < g−b,
* summed over these blocks, the nullity of the **actual** first
  r(X) labels in each slice is O(n/F), using local ranks throughout.

These conditions suffice for expected O(n + F³⁰⁰ h) comparisons
in the mixed theorem. Specifically the last assumption is only
needed for the dense test. There is no maximum over alternative
orders in it. The first two conditions can be checked by unweighted
enumeration given a slice and reservations.

For δ = 1/F or F⁻⁵, the probability of |S| > 2g/F is at most
exp(−Ω(g/F)) by binomial concentration. Apply (2) and (4) on
the good event, using the unconditional nonnegative overload
expectations as upper bounds. The expected distance is

    O_{α,q}(g δ^64 + g exp(−Ω(g/F))).

As usual, to estimate signs with i included, divide by δ. Indeed
on sampled labels every disagreement costs at least one unit of
distance and the sign with i included is independent of i's coin.
For large enough F we have m ≥ 64, and a bounded initial range of
F can be absorbed using the general comparison bound.

For the dense test this costs O(g/F) disagreements. The ideal
positive signs already approximate the quota prefix within O(g/F)
in expectation by the weighted sample estimate. That prefix differs
from actual greedy by twice its nullity, proving test 1.

For the sparse test only g > F⁷ matters. The expected number of
wrong signs is O(g/F³¹⁵). The reinsertion lemma bounds the chance
of more than F⁷/4 ideal zeros by exp(−Ω(F²)), by reducing the
constant in its choice of t. Otherwise a zero set larger than F⁷/2
costs at least half its size in wrong signs. This proves test 2.

## Example and limit

Take q = 2, p identically one and g a multiple of 2D for fixed even
D ≥ 130. Partition a slice into groups of size D, cap each at D−1
and truncate the whole to rank g/2. For sets of size ≤ g/4 nullity
counts complete groups and dual nullity vanishes since the complement
still spans. For any U the slack is at least

    min((1−2/D)|U|, g−|U|),

so strict feasibility and the middle condition hold asymptotically.
If the cheapest half takes D/2 from each group it has zero nullity.
Yet another half can consist of whole groups, giving g/D wrong bits
under the worst-order selection test. This illustrates a difference
in the hypotheses for the same slice. The example itself also has
a simple direct algorithm when the groups are known.

On a [local hard prior](../prediction/LOCAL_RECORD.md), small-set
nullity in both orientations is already controlled on scales with
low relative comparison cost. There is no justification for extending
that control to a fixed fraction of the instance. In fact (3) is
particularly problematic on long low-slack prefixes. The unresolved
step is to exploit the remaining middle cuts jointly, or to split
them into slices without accumulating too much error. The bound on
the small cuts alone does not settle the general problem.
