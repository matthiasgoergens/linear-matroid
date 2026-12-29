# Can a comparison recognise an exchange?

[Adaptive probe credit](PROBE_CREDIT.md) bounds log loss at the expected number of membership probes using an approximate reference mask.

Consider a minimum basis G and an independent optimum H drawn from
the same prior on orders. Compare x and y. If x is cheaper, H might
contain y and allow replacing y by x. G certainly cannot. How many
membership bits must we look at to spot the difference?

Here is a necessary condition for superlinear comparison complexity.
It concerns a single prior with both the local compression bounds of
[Local record](LOCAL_RECORD.md) and control of **joint** tests. In
particular the comparison can determine which test to run. A probe
reads one membership bit of a supplied mask. It is a device for
analysing the prior, not an operation available to the optimiser.

## The test bound

Fix a ceiling N ≥ 2. Use R(N), d = 0.1735 and the comparison price a
as in Local record, choosing the price and prior afresh below. Again
1/a = Θ(R(N)). Run any experiment with transcript T costing c expected
comparisons. Include its random seed in T. Given T, run any adaptive
test of at most m ≥ 1 probes. The difference in acceptance probabilities
between (T,G) and (T,H) is at most

    O(√(ac L(m))),      L(m) = log₂(2m) (1 + log₂ log₂(2m))².      (1)

The same prior works for all m. If one fixes a single budget m before
choosing the prior, replace L(m) by log₂(2m). The bound also applies
to expected conditional total variation of probe transcripts, by
choosing the best accepting leaves separately at each T.

For example, suppose a verifier always accepts the real answer and
rejects an independent one with probability β. Then β² ≤ O(ac L(m)).
This applies even to a verifier that checks a different small part of
the answer for each comparison outcome. We require that comparisons
be made before inspecting the supplied mask.

## A consequence for competing pairs

Fix x,y. Let A be the event that the answer contains x, omits y and
allows replacing x by y. Let B be the opposite event. Write u,v for
their probabilities. If both events have depth-m membership tests
with respective error probabilities δ and ε under the prior, then

    min(u,v) ≤ δ + ε + O(√(a L(m))).                            (2)

Indeed, compare the two keys. If x is cheaper test B, otherwise test A.
With exact events the acceptance gap is qv + (1−q)u, where q is the
probability x is cheaper. For approximate events the change in the
gap from the A test is the covariance of its signed error with the
indicator that y is cheaper. Its absolute value is at most δ. The
other test costs at most ε by the same argument. Apply (1).

Thus if R(N) diverges and both directions occur with constant
probability, at least one direction requires **exponentially many**
membership probes in Ω(R(N)/(1+log₂ R(N))²) for sufficiently small
constant error. This also applies to expected probe counts under
the prior by truncating at a sufficiently large constant multiple
and using Markov's inequality.

We can remove the logarithmic loss for any fixed target τ > 0.
Give half the weight below to one extra scale tuned to

    m₀ = min(N, ⌊2^(κ R(N))⌋).

This is legitimate because R(N) is defined independently of the
chosen prior. The constant in a ≤ C/R(N) is uniform in the scale
weights. For sufficiently small κ > 0 depending only on τ and
sufficiently large R(N), the gap for one comparison at m₀ is at
most τ/2. The other half of the weight preserves (1). **On this
same prior, every pair with u,v ≥ τ has a direction requiring more
than m₀ probes at error τ/5.** If m₀ reaches the ground set size
there can be no such pair, since reading the whole mask suffices.

There is some exchange mass at every x. With uᵧ,vᵧ defined as above,

    Σᵧ uᵧ vᵧ ≥ pₓ(1−pₓ) > 0.079.

For independent G,H with x in G but outside H, some y in H but
outside G allows the swap in both bases. Indeed the fundamental
circuit of x in H has a member other than x outside the closure of
G minus x, since otherwise x would be in that closure too. Take a
union bound and use independence. The numerical bound uses the
marginals below. Consequently if a bounded list captures a constant
part of this sum, it contains a pair subject to the exponential
conclusion. The mass might instead be spread over many partners.
We have no general way of ruling that out or of implementing the
tests cheaply when the mass concentrates.

## Choosing the same prior for both tasks

All entropies are in bits. Let Zⱼ be G with each bit independently
flipped with probability λⱼ = 2^(−ℓⱼ), independently of the experiment.
Choose ℓⱼ ≥ 2 and weights wⱼ ≥ 0 summing to one. Put

    F(G) = Σⱼ (wⱼ/ℓⱼ) H(Zⱼ),       μ = 0.00025.

Here F acts on laws. Dropping coordinates cannot increase F. Permuting
or complementing fixed coordinates preserves it. For any coupling
of two masks G,D of equal length,

    |F(G) − F(D)| ≤ E distance(G,D).                           (3)

Replace one coordinate at a time, using the same noise on all other
coordinates. Their joint entropy is unchanged. Conditional on those
noisy bits, the two probabilities for the replaced noisy bit lie in
[λⱼ,1−λⱼ] and differ by at most the conditional mismatch probability
of the clean bits. Binary entropy has derivative of magnitude at most
log₂((1−λⱼ)/λⱼ) ≤ ℓⱼ there. Average and telescope.

Maximise (V − μ(W+F))/n in the notation of Local record and tune a
to make the maximum d. That argument still applies. In particular
W+F ≤ 3n/4, so d+3μ/4 < 0.174 as needed for ticket repair. We use
only finitely many scales since probes never need repeat a label.

For a compression with **one** retained auxiliary instance the
[local charge](LOCAL_RECORD.md#charge-a-compression) becomes

    d E k + g + μ(B+U + Σⱼ (wⱼ/ℓⱼ) I(Zⱼ;T))
      ≤ ac + E[e + (1+2μ)s].                                   (4)

Here g is the expected child shortfall using the new objective.
Conditioning on T subtracts the indicated mutual informations from F
on average. At each leaf drop the removed bits, then apply (3) to
the auxiliary answer, paying at most the expected s at that leaf.
The W calculation and the predictor simulation are unchanged.
In particular forcing, the single-label bounds 0.0867 ≤ pᵢ ≤ 0.9133,
and the slice bounds survive. Separate children can lose correlations.
We do not infer connectedness by adding their entropies.

## Reading an adaptive test through noise

Keep the original instance as child in (4). For any scale with
positive weight we get I(Zⱼ;T) ≤ ac ℓⱼ/(μ wⱼ). Write λ = λⱼ.
Replace the accepting and rejecting leaves of a test by +1 and −1.
Remove repeated probes along paths. For a subtree with b probes
remaining, replace a leaf value v by (1−2λ)^b v. At a query i with
transformed child scores f₀,f₁, use the score

    (1−λ) f_{zᵢ}(z) − λ f_{1−zᵢ}(z).

The absolute value stays at most one. Given the clean mask, the noisy
bit at i is independent of both child scores. Averaging over it cancels
the wrong child and multiplies the correct child's mean by 1−2λ.
Induction gives the clean score times (1−2λ)^m in expectation.
This signed calculation may evaluate both children. It only witnesses
a statistical distance and need not be efficient.

Apply this transformation separately at each T. Comparing the joint
law of (T,Zⱼ) with the product of its marginals, Pinsker's inequality
bounds the original acceptance gap by

    (1−2λ)^(-m) √((ln 2)/2 · ac ℓⱼ/(μ wⱼ)).

Use ℓⱼ = 2 + 2^j for j from zero through the first with 2^j ≥ log₂ N.
Give j weight 1/((j+1)(j+2)), putting the leftover on the last scale.
For the first j with 2^j ≥ log₂ m, Bernoulli's inequality gives
(1−2λ)^m ≥ 1−2mλ ≥ 1/2. This proves (1). For a single budget put
all weight on that scale.

[Lean](../../LinearMatroid/NoisyProbe.lean) proves locality, boundedness
and the exact expectation identity for adaptive tests with rational
scores under the stated single-bit conditioning law. The product-law
instantiation, entropy argument, prior construction and matroid
consequences are written proofs.
