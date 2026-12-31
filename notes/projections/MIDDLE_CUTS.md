# Where the sparse release argument stops

[Cyclic pilots](CYCLIC_PILOT.md) bypass these estimates when nearly tight cyclic flats have short chains and a few low-slack constraints cover the winners. The example there violates both uniform budgets.

This is a handoff for the argument after [local overload](LOCAL_OVERLOAD.md).
The aim is to handle many nearly tight sets at once. The formula
below isolates the unresolved estimate. It is a way to analyse a
proposed hidden slice, not a procedure for finding the slices.

## What is known on one slice

Let X be a slice of g labels with local rank r. Use q copies and
interior integer reservations p summing to q bases. Write p(U) for
their sum on U and

    D(U) = q r(U) − p(U).

Freeze the exterior of a Bernoulli sample S at p. Greedy on the
remaining copies gives counts c. The ideal uniform release z has
the same exterior and fills the first p(S) sampled clones in
cheap-first order, with q consecutive clones per label.

For each U let Z(U) be its number of clones in that filled prefix.
The exact identity from the union rank formula is

    ‖c−z‖₁ / 2 = max_U [Z(U) − p(U ∩ S) − D(U)].

The right side is always nonnegative by U empty. The important
feature is the **single maximum**. Summing over nearly tight sets
could charge the same missed clone many times. The maximizing set
may depend on the sample and the hidden order.

Fix b below g/2. On sets of size at most b use the local overload H,
and on complements of such sets use its dual H*. What remains is

    J(S) = max(0, max_{b < |U| < g−b} [Z(U) − p(U ∩ S) − D(U)]),

taking zero if there are no middle sets. In particular

    2J(S) ≤ ‖c−z‖₁ ≤ 2(H(S) + H*(S) + J(S)).

The old sufficient condition D(U) ≥ q|S| throughout the middle
makes J vanish. This is expensive. For a half-density staircase,
many long prefixes can have one spare place regardless of their
size. See [the explicit example](PAIR_SLACK.md). Its small prefix
slack does not by itself say that the sample answer is wrong.

## The two different accuracy requirements

Take F = (1+log* n) ⌈log₂(2(1+log* n))⌉² at the original instance
size. Keep all hypotheses of [the rank test](LOCAL_OVERLOAD.md#replacing-the-sampling-tests)
except the middle slack floor. The following bounds, summed over
the indicated strict slices, suffice in its place.

| Pilot | Slices | Sufficient bound on Σ 𝔼 J |
|---|---|---|
| Dense, δ = 1/F | g > F³ | O(n/F²) |
| Sparse, δ = F⁻⁵ | g > F⁷ | O(n/F³⁰⁵) |

Indeed on the sample a wrong sign costs at least one copy of
distance. A label's sign with its own inclusion forced is independent
of its inclusion coin. Divide the expected distance by δ, then use
the small and co-small estimates and the same ideal gap tail as in
[the decoder](WEIGHTED_GAP.md). This yields O(n/F) dense sign
errors and O(n/F³⁰⁰) sparse sign errors, respectively. The dense
case still pays for nullity at the actual quota prefix. The powers
are sufficient for that decoder and have no proposed optimality.

The sparse row asks more than the decoder intrinsically needs.
It only uses the expected volume of **large sets of neutral signs**.
A discrepancy that changes positive to negative is harmless for
that test. A direct tail bound could avoid the second estimate.

## An unfinished way to attack the dense row

Let A be the cheapest r(X) labels in the slice. For fixed U put

    aᵢ = q 1_{i ∈ A} − pᵢ,
    B(U) = Σ_{i ∈ U} (1_{i ∈ S} − δ) aᵢ.

The prefix of all sampled clones from A and the ideal filled prefix
are nested. Their lengths differ by |B(X)| since Σ aᵢ = 0.
Consequently

    J(S) ≤ |B(X)| + max(0, max_middle [
                B(U) − (1−δ) D(U) + δq (|A ∩ U| − r(U)) ]).

This follows by substituting the first prefix for the second and
expanding the centred sum. The last parenthesis is at most the
nullity of A by monotonicity of nullity. The term 𝔼|B(X)| is at
most q√(δg), which fits the dense budget for g > F³. Thus one
specific missing estimate is an upper bound for the expected
maximum of B(U) with penalty (1−δ)D(U). The same substitution can
be far too crude for the sparse row, even if the exact J vanishes.

Three things to check before using a concentration argument follow.

1. The inequality for one fixed U does not bound the maximum.
   [Slack codes](../pivots/SLACK_CODE.md) bound the complexity of
   low-slack families under a hypothesis on a prior. Their slack
   uses true marginal probabilities. Passing to integer reservations
   and then to contracted slices needs a proof in the required
   direction. A small upper bound on rounded slack alone does not
   imply the analogous upper bound on the original slack.
2. The [twelve references](../prediction/TWELVE_BASES.md) control
   prefix deficits on particular hard priors. They do not control
   total variation over a long flag. The [six-label example](WEIGHTED_GAP.md#bounded-prefix-deficit-can-still-cost-linear-variation)
   separates those quantities. Splitting at every low cut can be
   expensive even if a coarser description is cheap.
3. In the small-set argument, the small maximizers have admissible
   union, and deleting a sampled demand can only lower the score.
   A size-restricted middle family need not be closed under union.
   Also removing a sampled loser can increase a signed sum. The
   falling-factorial argument does not transfer directly.

## Other unfinished directions

* **Recombine two feasible vectors.** Replace A by the actual
  greedy basis G and consider qG on S and p outside. Now
  |G ∩ U| − r(U) ≤ 0 everywhere. The price is that the sampled
  winners need not form a prefix, so low excess gives feasibility
  after repair without showing that sampled greedy chooses them.
  A useful transfer would bound the further changes due to order.
  [Reservation paths](RESERVATION_PATHS.md) give an exact test in
  a related two-basis setting.
* **Recover only easy pieces.** A decomposition need not cover
  almost all labels if its good pieces can be screened cheaply.
  [Face screening](../prediction/FACE_SCREEN.md) tests a proposed
  family. The open cost is obtaining useful proposals without
  knowing the hidden order.
* **Keep the quantifiers separate.** On a hypothetical
  [local record](../prediction/LOCAL_RECORD.md), near independence
  and coindependence hold on scales cheap relative to the record.
  The proof does not give b = αg for every large slice. Even a
  complete middle-cut estimate under that assumption leaves the
  problem of producing a suitable decomposition or obtaining a
  report on a smaller part.

No general solution or impossibility statement follows from these
calculations. The displayed estimates here are written arguments.
The [Lean file](../../LinearMatroid/LocalOverload.lean) covers parts
of the small-set proof only.
