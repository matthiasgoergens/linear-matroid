# Paying entropy deficit on a projection

[Stream replay](STREAM_REPLAY.md#a-sparse-projection-chosen-after-seeing-the-order) uses single-label coverage and pays the mean conditional divergence with an absolute constant.

[Sparse projections](SPARSE_PROJECTIONS.md) allow any O(n) missing
pairs, including the twins at the end of this note.

Fix any matroid and any prior on its strict weight order Π. Draw a
subset S of labels, possibly depending on Π. For every possible order
in the support require

    Pr[i,j ∈ S | Π] ≥ 1/h    for all distinct i,j,

where h is a positive integer. For each S choose a reference order law
Q_S obtained by sorting independent atomless real keys on S. Set

    D = E_S KL(law(Π restricted to S | S) || Q_S)

in bits. There is a deterministic comparison tree, correct on **all**
orders, of expected cost O(h²n + hD). The tree can depend on the
prior and models. The actual S is hidden. Structural computation is
free. The proof is mathematical, with selected steps checked in Lean.

This differs from fitting a product to the whole order. We need only
see both endpoints of each relevant exchange with constant probability.
The rest of the order can contain arbitrary dependencies. For example
in independent groups of size at least four with half-wise independence,
sample half of each group rounded down. Pair coverage is at least 1/10
and D vanishes. No witnesses need to be reserved.

## First, a direct proof for uniform references

In this case the **same** deterministic median tree works for all
priors and masks. Use the [pointwise bound](ORDER_ENTROPY.md) with
Q = Σ q(d(x)) over actual greedy threshold arrows x → y(x). Its
comparison cost is O(n + Q). Let Q' count just arrows inside S,
still measured in the original ranks. Then E Q' ≥ E Q/h.

For fixed S of size t, encode the induced order twice, in the primal
and reversed dual. Send the full basis bits and the multiplicities of
the exchange extrema in each respective code, in at most 3n bits.
[These counts determine the threshold identities](HALF_GROUPS.md#2-a-short-description-of-all-thresholds)
even when competitors lie outside S. In each code use t rank cells
as in ORDER_ENTROPY with the **original** bit width L. Send absolute
suborder ranks except for nonbasis nonloops whose threshold is in S.
For these send the positive suborder offset from that basis member.
The offset is at most d(x), so the saving is at least q(d(x)).
The two lengths sum to at most 6n + 2t(L+1) − Q'. The codes may
depend on the full order, but each decodes the suborder. Thus

    E[Q' | S] ≤ 6n + 2t(L+1) − 2H(Π restricted to S | S fixed).

Since t log(n/t) = O(n), this proves the bound, including t = 0.
Here coverage is only needed on **actual threshold arrows**. One
can even replace coverage by E Q' ≥ E Q/h directly.

### The random sparse prior

Take a uniform random family of K = floor(√(n!)) distinct orders,
then the uniform prior on this fixed family. Let S be an independent
uniform subset of size t = floor(n/4). For large n, h = 32 suffices.
For each fixed S, each of t! outcomes has frequency with mean 1/t!
and variance at most 1/(K t!), by sampling without replacement.
Hence expected chi-squared divergence is at most t!/K and expected
KL is at most t!/(K ln 2), using ln x ≤ x−1. Average over S and
apply Markov. With high probability D ≤ 1, even though the full
uniform deficit is about half of log(n!). This answers the example
in section 7 of [Claude's note](https://github.com/matthiasgoergens/linear-matroid/blob/af0deb2/FOR_CODEX.md).
It also gives a criterion for specific families without randomness
in how the family was constructed.

## Arbitrary product references

Assume D finite. Given S and Π, lift the order on S to real keys by
drawing from its reference conditional on that suborder. Insert keys
outside S anywhere strictly consistent with Π. Conditional on S the
divergence of the lifted **S keys alone** from their product reference
is exactly the corresponding order divergence, by the chain rule.
Extend the reference marginals to other labels arbitrarily, say by
normal laws. No divergence bound is needed on those keys.

Use [the pilot algorithm](ANCHOR_INFORMATION.md#2-a-pilot-sample-and-a-frozen-batch)
with hidden variable S, γ = 2⁻²⁴/h, m₁ = 2²⁴h and ratio R = 1024.
Make two changes.

* Start each stage afresh, forgetting all point status.
* Keep only the pilots, the random tape and each active label's fate
  (win, lose, continue) as public history for later searches. Forget
  the frozen reports and comparison paths after computing the fates.
  Use the posterior given precisely this reduced history.

Thus the searches and the endpoint completions are functions of Π
and independent coins alone. In particular, the list of charges and
their threshold identities are conditionally independent of S given Π.
Correctness uses only interval containment. Forgetting points can
increase future work but does not change the charge identity.

Write A = Σ ms for the stage bill and C for total charge weight
(each charge at scale m weighs m). Then A ≤ m₁ n + R C, and the
same right side covers the terminal sort up to an absolute constant.

The crowded and excessive estimates of sections 3–4 there give
expected exceptional weight O(hn). To spell out the dependence,
crowded hits contribute O(Σ mn d³/γ), where d = 2^(−m). Round light
brackets outwards using the overlay of reference quantile grids for
S. Count a light hit as excessive when its **rounded** mass exceeds
√d. The pilot information estimate charges O(H(S)/γ + n) in total.
Indeed the pilot reports are retained, so their information about S
still telescopes, with the intervening fates contributing nonnegative
information. The sorted bin entropy calculation is within one stage.
Use half-open bins and include both entire endpoint bins when rounding.
Even an inserted key outside S on a grid boundary costs at most d/8
per endpoint by atomlessness. The estimates do not assume that the
inserted keys follow their reference laws.

For each source with charges choose its last charge, breaking ties
deterministically, **before** testing coverage or excess. This keeps
at least C/3 by geometric growth and at most two charges per stage.
Keep arrows inside S and then drop exceptional ones. If V is the
remaining weight,

    E C ≤ 3h (E V + O(hn)).                                  (1)

Thin these arrows once more by independent fair red/blue colours,
keeping red to blue only. Include the colours in the independent
tape. From now on V denotes the thinned weight, replacing E V in
(1) by 4 E V. No selected threshold is a selected source.

## A message that never reads keys outside the projection

Condition on S and on the independent tape. Send all pilot reports
(m+3 bits each, with dummy codes for skips). They reconstruct the
prefix chain, all its labels and their order. Send the fates, point
flags, both basis bitmaps, both threshold multiplicity vectors and
selected charge flags in at most 16s bits per stage. These fields
also specify the minor at the next stage. No frozen search reports
are required to reconstruct the next posterior.

Send two sorted lists for each prefix chain of u anchors.

1. Their bin numbers in the quantile overlay, of size O(n/d).
2. For each anchor, the number of **nonselected** S keys strictly
   below it, excluding sources selected anywhere in the run.

The second list is monotone even for anchors outside S. Both lengths
are known. By coding successive differences with a prefix integer
code the cost is O(u + u log(1+n/(du))) for u positive, zero otherwise.
As E[u | stage entry] ≤ dT and T ≥ nd, Jensen gives O(mdT) expected
bits. Summed over stages this is O(n). The entire expected length is

    E length ≤ O(n) + (2γ + 16/m₁) E A.                       (2)

Indeed T = ceil(γs + nd), nd > 1, and Σ md is bounded.

Fix any message in the image. Read just the nonselected S keys.
The second list now positions each selected threshold relative to
every anchor at its stage, using equality of IDs for coincidences.
If the threshold is a point, this suffices to locate it relative
to the source slots. Otherwise its own frozen search is known from
the pilot prefix, so its gap and its formal slot are determined.
The threshold lies between the source slots for at most one possible
source bracket. Round that bracket outwards using the first list.
Reject missing brackets or rounded mass above √d. On a genuine
message the source key must lie in that rounded interval.

Under the product reference on S these tests, given the nonselected
keys and a **fixed** message, involve distinct independent keys.
Their simultaneous probability is at most 2^(−V/2). The message need
not be a function of S keys. Apply the true conditional kernel from
S keys to messages also to reference keys, outputting a dummy wherever
the constraints would fail. This preserves the true law and bounds
each reference message probability by its test probability. Data
processing and the prefix inequality therefore give

    E V / 2 ≤ D + E length.                                   (3)

## Accounting and scope

Substitute (2) and (3) in (1) after thinning. The coefficient of
E A in the resulting bound on E A is at most

    1024 · 24h · 18/(2²⁴h) < 1/2.

Thus E A and the terminal sort cost are O(h²n + hD). Fixing a tape
no worse than average gives the deterministic tree. In the uniform
case the first proof gives the sharper O(h(n+D)).

[Lean](../../LinearMatroid/ProjectedPriors.lean) checks the finite weighted
coverage step and the final absorption after clearing denominators.
The information estimates and algorithm remain written proofs.

## Why pair coverage alone cannot finish the problem

Let n = 2r and concatenate two copies of one uniform permutation of
r names, with distinct labels for the copies. Write T for the names
with both copies in S. The expected size of T is at least r/h.
Even if S depends on the order, the common order U of T satisfies

    H(U | S) ≥ E log(|T|!) − H(S).

Indeed for given S and U there are only r!/|T|! possible original
permutations. Under any product reference on a fixed S the two copy
suborders are independent. Under the true law they agree, so data
processing and the divergence decomposition for products give
D ≥ H(U | S). For fixed h this is Ω(n log n), by convexity and
H(S) ≤ n. The [block cut theorem](SUBORDER_CUT.md) handles these
same inputs immediately by keeping twins together.

This identifies a specific cost of demanding coverage of **all**
pairs. In the uniform proof one can instead ignore pairs that never
occur as thresholds, or pay directly for their contribution to Q.
