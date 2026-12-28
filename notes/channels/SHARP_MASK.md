# Charge only mistakes on monochromatic components

This strengthens the [mask entropy lemma](MASK_ENTROPY.md). It
provides the forecast for the [three-quarter bound](BATCH_VARIANCE.md).
[Variable-width windows](SCORE_WINDOWS.md) improve the error factor in (1) from ℓ³ to ℓ².
The [switch theorem](MASK_SWITCH.md) uses the same forecast at all densities simultaneously.
Write H for entropy in bits and ℓ(x) = log₂(2/x) for 0 < x ≤ 1.

Let G be the optimum on an m-element matroid M under a known prior
on strict orders, p its membership marginals, and A any random set.
Use only the separate laws. Write

    θ = H(A)/m > 0,        s = E[r_M(A)−p(A)].

**Theorem.** There is a partition into small blocks of total size
vm and at most one residual block, with an ordinary matroid on
each block. All choices are made before comparing the real keys.
For absolute positive constants,

    v ≥ Ω(θ/ℓ(θ)²),      maximum small size ≤ O(ℓ(θ)²/θ),
    E |Y △ G| ≤ O(s ℓ(θ)³ v / θ²),                             (1)

where Y is the union of block optima. The factor v in the error
bound is useful. We only need to pay for repair from the labels
taken out of the large recursive problem.

## 1. Group by the difficulty of guessing the next bit

Set t = c θ/ℓ(θ) for a sufficiently small absolute c. Join pairs
whose A-bits disagree with probability less than t. Take components
D, each with a representative and a spanning tree. Use a public
order of the components. Let e_D be the minimum expected error in
predicting the representative's bit given the **entire mask on all
previous components**. In particular any rule seeing only some of
that history has error at least e_D.

The chain rule applied one component at a time gives

    θm ≤ ∑ H₂(e_D) + m H₂(t) ≤ m H₂(∑ e_D / m) + m H₂(t).

Indeed the conditional entropy of a binary bit is at most binary
entropy of the mean conditional Bayes error by concavity. Given
the representative, edge disagreement bits recover the other bits.
Pad the error list with zeros. Choose c so H₂(t)+H₂(4t) < θ and
4t < 1/2 throughout, possible since H₂(x) ≤ x log₂(e/x).
Thus ∑ e_D ≥ 4tm. Discard densities e_D/|D| < 2t, losing at most
2tm. Among the O(ℓ(θ)) dyadic bands starting at 2t choose one

    β ≤ e_D/|D| < 2β

carrying at least Ω(tm/ℓ(θ)) error. Use its components as small
blocks, all others together as the residual block. Then

    β ≥ 2t,     βv ≥ Ω(θ/ℓ(θ)²),     |D| ≤ 1/(2β) in the band.

These give both size claims. The partition is fixed for the rest
of the proof.

## 2. Charge score loss only on changed labels

Let cᵢ = Pr[i ∈ A]. As in the [grid construction](MASK_ENTROPY.md#make-every-basis-nearly-tight-on-average),
bucket these scores in decreasing order with width w = βt/1000.
For some offset the ordered slice matroid N has optimum within
2s/w expected bits of G. Fix a reference basis B₀ obtained by
greedy in decreasing score order. It is a basis of N and maximises
the score on M.

Let K be the maximum connectivity in N of a union R of the blocks.
Complement so R contains only small blocks. In N take the reference
order and stably promote R, obtaining basis B. Separately promote
its complement, obtaining C. The counts of B and C in R differ by
exactly K. Each differs from B₀ by at most K exchanges. Indeed
every newly taken label is on the promoted side and the extreme
counts differ by K.

Every N-basis has the same counts per score bucket. Thus for B
and C the total score loss relative to B₀ is at most wK, by pairing
changed labels inside each bucket. For every interpolation
u = (1−a)1_B + a 1_C, 0 ≤ a ≤ 1, we obtain

    E[r_N(A)−u(A)] ≤ s + wK =: S.                               (2)

Here r_N ≤ r_M and c(B₀) ≥ c·p. In particular we have avoided
the cost wm for replacing an arbitrary basis.

## 3. Reveal mixed components exactly

For a fixed a let J comprise the small blocks in R with u(D) at
distance at least 1/4 from the integers. Use the [block resampling
lemma](../rivals/SLACK_GRAPH.md#prescribed-blocks-instead-of-singletons)
on **all original components**, keeping those outside the band
separate in this experiment. All cross pairs have disagreement
probability at least t. By (2) there are independent subsets Z_D
of the components, with marginals u, whose union Z satisfies

    r_N(E)−E r_N(Z) ≤ 2S/t.

They are independent of A. Use the potential from the [block
forecast](MASK_ENTROPY.md#forecast-just-the-components-whose-counts-can-change).
Start with E r_N(Z). Visit J in public order. Replace Z_D by the
actual A ∩ D and add u(D−A) permanently to the potential. Every
increment is nonnegative, **including on mixed components**. With
the other components fixed at T,

    r_N(T ∪ Z_D) ≤ r_N(T ∪ (D ∩ A)) + |Z_D−A|.

Average over Z_D. The same bound on untouched components shows
the terminal value is at most r_N(A)+u(E−A). The expected total
increase is at most S+2S/t.

Before visiting D predict the representative by the cheaper of
forcing all of D in or all out. These two potential increases sum
to at least 1/4 as in the original forecast. Conditional on T, the
full rank increment is integral and the mean random increment is
at most both that integer and u(D). The difference between the
integer and u(D) in absolute value is at least 1/4. This holds
before averaging over T, so an incorrect prediction on a
monochromatic block costs at least 1/8.

The rule sees only earlier components. Its unconditional mistake
probability is at least e_D. The probability of a mixed block is
at most t(|D|−1) by the spanning tree. Thus the probability of a
charged mistake is at least β|D|/2. Summing,

    (β/16) ∑_{D∈J}|D| ≤ S+2S/t.

For uniform a, any component on which the two basis counts differ
has probability 1/2 of meeting the fractional-part test. The sizes
of all such components in R sum to at least K. Consequently

    βtK ≤ 96(s+wK),       K ≤ 107s/(βt).

The [local cut construction](../cuts/LOCAL_CUT.md#local-construction)
on N now gives ordinary block solves with at most 3K bit errors,
using the two unpadded primal pools. Add 2s/w for the grid change.
Since tβv ≥ Ω(θ²/ℓ(θ)³), the result is (1).

The Bayes argument uses the earlier full components only in a
probability calculation. The comparison algorithm never asks for
any of those bits when it uses this approximation.
