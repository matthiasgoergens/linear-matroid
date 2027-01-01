# Sample on the lattice of cyclic flats

[Deterministic grid estimates](../repair/FLAT_SCALE.md) use a strict lattice potential for repeated keys without a restriction on the meet and join defects.

[A shared correction](PILOT_CORRECTION.md) lets many conflicting labels enter the sample together. A four-quota example shows the limit of this approach.

The [assignment algorithm](SLOT_PILOT.md) needed one basis filling
every cyclic flat. We can instead choose the sampling direction
**separately for each label**. The proof uses supermodularity on a
lattice which need not be distributive. It needs no matching.

## Which way can a label be sampled?

Fix a finite matroid M. Its cyclic flats are the flats that are unions
of circuits. In their inclusion lattice the meet of Z,W removes the
coloops of their intersection and the join closes their union. Indeed
the remaining intersection is a flat and contains every circuit of
the intersection. Closing a union of circuits again gives a union of
circuits. Call the removed labels D and the added labels K. Put

    σ = r(Z) + r(W) − r(Z ∩ W) − r(Z ∪ W) ≥ 0.

Let h count strict steps in a longest chain. A simple rule is to
sample by deletion (A) if the label never belongs to D, and by
contraction (B) if it never belongs to K. Break ties arbitrarily.
Keep the k labels that fail both tests at unit multiplicity (R).
The two failures can have different witness pairs.

**Theorem.** For any n-label minor of M, n ≥ 2, put H = 1 + log* n,
L = ⌈H log₂(2H)⌉ and P = L ⌈log₂(2L)⌉. For every integer d ≥ 8,
exact minimum basis selection takes expected

    O(n + (h+k) P d⁴ 4^⌈log_{d/4} L⌉)                            (1)

weight comparisons on each input. Break ties by public IDs. The
unweighted computation can be exponential. In particular choose
d = 4·2^⌈√log₂(2L)⌉ to get linear comparisons whenever
h+k ≤ n/L^(1+η) for any fixed η > 0.

More generally partition the labels into A,B,R with |R| = k so that
for **each** pair of cyclic flats

    (P−1)(|D ∩ A| + |K ∩ B|) ≤ σ.                               (2)

The simple rule makes the left side zero. Only labels of the input
minor need to be classified, since fixed labels incur no extra cost.

A common saturating basis B implies the simple rule works with k = 0.
Indeed the difference of the ranks of Z,W and their meet and join is
both |D| + σ and |D ∩ B| − |K ∩ B|. Conversely truncate four parallel
pairs to rank three. Every flat is a union of pairs, so intersections
lose nothing and all labels can use A. No basis meets every pair.
More generally truncate m ≥ 3 disjoint uniform blocks of size 2b
and rank b to rank b⌈m/2⌉. Proper cyclic flats are unions of fewer
than ⌈m/2⌉ whole blocks, since below the truncation rank closure and
circuits are unchanged. Thus h = ⌈m/2⌉ and k = 0 despite linear rank.
These examples separate hypotheses, without claiming new algorithms
for laminar matroids.

## The sample is a matroid

In any call write C for contracted labels and E for the v remaining
live labels. Delete the rest. First record and delete live loops and
coloops. For each live label use aᵢ occurrences. For a visible set
of occurrences with counts xᵢ define

    f_x(Z) = r(Z) − |C ∩ Z| + Σ_{i ∈ E ∩ B ∩ Z} (aᵢ−1)
             + Σ_{i ∈ E−Z} xᵢ.

Use the minimum over Z minus the minimum at zero. At unit a this
is exactly minor rank, since r(S) = min_Z [r(Z) + |S−Z|].
For equality remove the coloops of the closure of S. Each removed
coloop belongs to S. The constant |C| cancels on normalization.

Choose an integer 2 ≤ q ≤ P. Independently for A and B labels use
aᵢ = q with probability 1/q and zero otherwise. Keep aᵢ = 1 on R.
For fixed x the coefficients of membership in Z besides r(Z) are
−1 on C, zero on deleted labels, −xᵢ on live A and R, and
aᵢ−1−xᵢ on live B. The submodularity difference is |D| + σ plus
coefficients on D minus coefficients on K. The latter contribution
is at least −|D| − (q−1)(|D ∩ A| + |K ∩ B|). Thus (2) suffices.

There is joint submodularity in occurrences and Z. Apply fixed-set
submodularity at the common occurrences, then each occurrence
present on just one side costs no more on the join than on that
side. Taking minima preserves submodularity by using the meet and
join of the witnesses. The normalized function is monotone, integral
and has increments zero or one, hence is a matroid rank.

Before sampling, pin the lattice to the interval between the greatest
unit minimizers at empty and full. Greatest minimizers exist by
closure under joins and increase with the visible set by the same
uncrossing inequality. Thus all unit ranks survive and the argument
above still applies. Endpoints are free to compute.

## Error without a matching

Fix the true greedy basis G and prefixes Xᵢ through i labels in
increasing order. In the sample use consecutive copies, possibly
none. Write

    Hₐ(Z) = f_0(Z) − Σ_{j ∈ G ∩ Z} aⱼ.

Subtract the target count Σ_{j ∈ G ∩ Xᵢ} aⱼ from f at the sampled
prefix. The result is Hₐ plus a penalty of aⱼ for each processed
loser outside Z and each future winner inside Z. Write Fᵢ for the
negative of this result. It is supermodular. Write Uᵢ for the
greatest original unit prefix minimizer and Vᵢ for the greatest
maximizer of Fᵢ. Both chains increase. At Uᵢ the penalty vanishes
for **all** a. Reusing the unit witness shows that removing a prefix
label outside it drops rank by one, while adding a future label
inside it raises rank by zero. Diminishing returns proves the claim.
Thus H₁ is constant on the chain and globally minimal there, by
evaluating the unit objective also at the set G where all penalties
vanish.

Let pᵢ = Fᵢ(Vᵢ). Its increment is target minus actual sample count
for label i. Define

    cᵢ = pᵢ − Fᵢ(Vᵢ ∧ Uᵢ),
    bᵢ = max_{Uᵢ₋₁ ≤ Z ≤ Uᵢ} [Hₐ(Uᵢ₋₁) − Hₐ(Z)].

We claim

    max(0,pᵢ−pᵢ₋₁) + cᵢ₋₁ ≤ bᵢ + cᵢ.                           (3)

Use U,W for the consecutive unit witnesses, V,Y for the sample
witnesses and F,Q for the old and new scores. The difference Q−F
is increasing. For either score S tight at U, meaning S(U) = −Hₐ(U),

    S(Z ∧ W) − S(Z ∧ U) ≤ S(U ∨ (Z ∧ W)) − S(U) ≤ bᵢ.

The first inequality is supermodularity, the second uses S ≤ −Hₐ
and the fact that the join lies in the layer.

* A winner releases a penalty, so Q ≥ F and Q = F below U since
  the winner was outside U. Apply the display to Q at Y. Then
  Q(Y ∧ U) = F(Y ∧ U) ≤ F(V ∧ U) by uncrossing Y ∧ U with V
  and maximality of V. This proves (3) since pᵢ ≥ pᵢ₋₁.
* A loser adds a penalty, so Q ≤ F. Apply the display to F at V.
  The remaining difference F(V) − F(V ∧ W) is at most
  Q(V) − Q(V ∧ W) by increasing differences, hence at most
  Q(Y) − Q(Y ∧ W) by uncrossing V with Y ∧ W and maximality of Y.
  This proves (3) since pᵢ ≤ pᵢ₋₁.

Let e be the sum of absolute count errors. The final credit is zero
and c₀ = p₀ + Hₐ(U₀) ≥ 0. Also pᵥ ≥ −Hₐ(Uᵥ). Twice the positive
variation minus the net change therefore gives

    e ≤ 2 Σ bᵢ − 2c₀ + p₀ − pᵥ ≤ 2 Σ bᵢ + Hₐ(Uᵥ) − Hₐ(U₀).

The scaled endpoint optimizers need not be the original endpoints.

## Average and decode

The endpoint difference has mean zero. Write Σ bᵢ as one maximum
over tuples of layer choices. For each fixed tuple the mean is
nonpositive by minimality of H₁. A label contributes randomness only
in the layer where it enters. For winners in A use the retention bit,
for losers in B its complement. The centred term is q times the
centred oriented bit times membership in the chosen layer increment.
All other random terms cancel.

Greatest layer minimizers of Hₐ move upwards with these bits by
uncrossing, since Hₐ is submodular (use visible set G) and raising
a bit rewards inclusion. Along any increasing path concatenate their
trajectories in layer order, inserting endpoints. This is a single
chain, so at most h positive own responses occur. Apply the
[tilted sampling lemma](PILOT_TILT.md#a-sampling-lemma) to obtain

    𝔼 Σ bᵢ ≤ 3√(qvh),       𝔼 e ≤ 6√(qvh).

Predict R directly from its sampled bits. For the other labels force
the label's own coin on and test whether at least ⌈q/2⌉ copies win.
Forcing multiplies expected count error by q, and a mistake costs at
least q/2. Thus expected total mistakes are at most 2 𝔼 e, including R.

Solve the sample once. A missing A has the sample as restriction
after forcing. For a missing B the sample is contraction of all its
forced copies. Indeed the contribution changes from −1 inside Z
and zero outside to q−1 inside and q outside when all copies are
included. The difference q cancels. Use the
[threshold primitive](../adaptive-tests/PILOT_THRESHOLD.md#1-a-threshold-primitive-independent-of-the-presentation)
on A and on the reversed dual for B, negating the latter test at
copy q−⌈q/2⌉+1. Symmetry makes the winning copies an initial segment.

For u sampled keys the [sample solve](../adaptive-tests/PILOT_THRESHOLD.md#2-sample-whole-blocks-once)
costs expected O(uP). The two batches cost O(v + u log₂(2+vq²/u))
in expectation conditional on the sample, hence O(v + uP) since
u log₂(v/u) = O(v). Use 𝔼 u ≤ v/q + k. Take

    q = min(P, max(1, floor(v/(144 h d⁴)))).

At q = 1 solve exactly. At h = 0 the only cyclic flat consists of
loops and all other labels are coloops. Otherwise the expected
mistakes are at most v/d² and the cost per call is O(v + (h d⁴+k)P).
The [repair recursion](../adaptive-tests/PILOT_THRESHOLD.md#3-adjust-density-on-the-successive-minors)
has at most four children of expected total size at most 4v/d.
They inherit the same lattice and orientation. Stop after
⌈log_{d/4} L⌉ levels and use the general O(vL) solver. Summing
gives (1).

## Scope

[Lean](../../LinearMatroid/LatticePilot.lean) proves (3) from the
stated score and lattice laws, the absolute variation estimate and
the aggregate defect arithmetic. The rank construction, probability
and algorithmic reduction are written proofs.

[Finite checks](../../scripts/check_lattice_pilot.py) at q = 2,3
cover all labelled four-element matroids under the simple rule
(all orders by relabelling), all orders on three parallel pairs
truncated to rank two with deletion sampling, and one order on
the graphic matroid of K₄ with a doubled edge and five exceptions.
They enumerate minors after loop and coloop suppression, testing
188,760 pilots, 441,008 occurrence count vectors and 326,570
extension identities. They do not test the extra freedom in (2).

The open case is large height or many conflicting labels with little
slack. Can we retain just a small subset of the conflicting labels,
or use a different lattice whose typical response path is short?
