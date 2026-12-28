# Splitting before or after a random minor

[Repeated greedy tests](PROBE_STABILITY.md) allow random masks formed
from a fixed number of adaptive synthetic bases.

**Update.** [A uniform reference basis](FACE_BUDGET.md) gives
simultaneous control over adversarial releases on hard priors.

Fix a strict weight order. Take C ⊆ U. Contract C, delete everything
outside U, and find the minimum basis **on the free labels** U − C.
Call it F. No independence or spanning assumption is needed. For a
release from a reference basis B, with free set S, use C = B − S
and U = B ∪ S.

Now partition the order into consecutive intervals. Make each
interval a matroid by contracting all previous intervals and
restricting to this one. These are the slices. Apply the same
contractions and deletions locally within each slice and take the
union L of the free answers. Write

    d(Z) = r_M(Z) − ∑ⱼ r_slice j(Z ∩ interval j).

This is nonnegative by diminishing returns. The following statements
hold for arbitrary matroids.

1. **Pointwise.** |L − F| ≤ d(C) and |F − L| ≤ d(U). No multiplier
   depends on the number of intervals. Both bounds are computable
   without weight comparisons once the intervals are supplied.
2. **On a hypothetical hard sequence.** If the general linear
   comparison conjecture fails, there are hard priors on which a
   cheap interval partition has E |L △ F| = o(n) for every fixed
   independent three-way sampling rule described below. This includes
   contracting, deleting or retaining each element at arbitrary
   common rates. The same partition works for all those rates.

The first statement gives a certificate for approximate answers to
release queries. For example, after local solves, [shared sample
repair](../repair/SQUARE_REPAIR.md) recovers F in expected linear comparisons
if the expected sum of endpoint defects is
O(n/(log n (1 + log log n))). Later we use the weaker o(n)
guarantee to study possible counterexamples.

## The two-slice identity

Let A be the earlier slice. Then

    d(Z) = r(Z) + r(A) − r(A ∩ Z) − r(A ∪ Z).

Put W = C ∪ (A ∩ U). In fact

    |L − F| = d(C) − d(W),        |F − L| = d(U) − d(W).

Inside A the global scan has extra contractions C − A. Every global
winner there also wins locally. The extra local winners number

    r(A ∩ U) − r(A ∩ C) − r(W) + r(C) = d(C) − d(W).

After A, the global scan has the effect of contracting W. The local
scan contracts A ∪ C, a superset. Every local winner there also wins
globally. The extra global winners number

    r(U) − r(W) − r(A ∪ U) + r(A ∪ C) = d(U) − d(W).

For example use two parallel pairs, both first members in A. Contract
the second member of the first pair and delete the first member of the
second pair. Leave the other two free. The local answer takes the
first member of the first pair and the global answer takes the second
member of the second pair. Both endpoint defects are one and d(W)
is zero.

Split again inside each slice. The directional errors obey the
triangle inequality separately. For either endpoint the parent
defect plus the two further defects is exactly the defect for the
refinement, since the intermediate ranks cancel. Induction proves
the result for any finite ordered partition. If the intervals are
out of order, this estimates error relative to the scan in the
imposed order. Interleaving errors need their own bound.

## A sampling test for the universal conjecture

Use [the extremal-prior construction](HARD_SPLITS.md), with an
augmented potential specified below. For this version require
**ordered slices** for the near-correct decomposition. The slices
can be selected using a transcript T of O(n) expected comparisons.
Their ordinary union of answers Y must have E |Y △ G| = o(n),
where G is the true optimum. Actual weight intervals give zero error.
The other hard-split conclusions hold for these slices. We make no
claim that the same augmented sequence works for arbitrary substitute
matroids on the blocks.

Write pᵢ = Pr[i ∈ G]. Choose two continuous functions f₀,f₁ from
[0,1] to [0,1]. Draw a mask Z by including labels independently
conditional on the order and T, with probabilities

    f₁(pᵢ) for winners,      f₀(pᵢ) for losers.

The functions are fixed across the sequence. Then

    E d(Z) = o(n).                                                (1)

Moreover each slice has asymptotically the same expected sampled
rank per label as the parent, in the weighted sense below. In
particular with a common rate t the unweighted rank curve

    R_M(t) = E[r_M(Bernoulli(t))] / n

satisfies, writing mⱼ for slice sizes,

    E sup_{0 ≤ t ≤ 1} ∑ⱼ mⱼ |R_slice j(t) − R_M(t)| = o(n).       (2)

An algorithm knowing the prior can sample directly when f₀ = f₁.
Separate winner and loser rates are analytical tests. No access to
the answer is assumed by a solver. An arbitrary reference basis
chosen in advance need not be covered by these sampling laws.

For a three-way release take two such profiles, with C probabilities
at most U probabilities, and use a common independent uniform draw
per label to couple them. Equation (1) applies twice. For actual
intervals the pointwise theorem gives the claimed near agreement.
For common rates one can even choose the two rates after seeing
the partition, before drawing the coins, by (2) and rank additivity
of the expectation defining the defect.

### Even the tests on unsampled labels agree

For common rates c < u, test every label x as if it were free,
leaving every other coin alone. The global test is whether x raises
rank over the other contracted labels together with all cheaper
free labels. The local version makes the same test in the slice.
Let D count differing tests, whether or not x was actually free.
For actual intervals, conditional on the order and partition,

    (u−c) E D = E |L △ F| ≤ E [d(C) + d(U)].

Indeed the two tests ignore x's coin, and when x is free they are
precisely the two decisions. Thus for any fixed positive free rate
the entire vector of test results disagrees on only o(n) labels in
expectation on the hard sequence. With c = 0 these are exactly
[Karger filter](../sampling/SAMPLE_CUT.md) survival decisions. With u = 1
one obtains the reversed dual test by complementation.

There is a second observable consequence. For a fixed macroscopic
weight interval A, let Z_A count positive global tests in A. In
expected absolute deviation over orders,

    E_coins Z_A = |A| [R_M(u) − R_M(c)] / (u−c) + o(n).

Use A as a slice in a partition into at most three intervals.
The local positive count times u−c in expectation equals the mean
free rank, the difference of the two sampled ranks in A. Use (2)
and the test disagreement bound. The claim is about conditional
means and makes no concentration assumption on the tests themselves.

### Why include a prediction penalty?

A posterior can change when we solve earlier slices. Thus sampling
from posterior probabilities in children need not agree with sampling
from parent probabilities. To avoid assuming they agree, give the
child the option of inheriting the parent's forecast.

For Lipschitz profiles with common Lipschitz constant b and any
integer λ ≥ 1 define a statistic

    x = min_u E [r_M(Z(u,G)) + λ ∑ᵢ (uᵢ − Gᵢ)²] / ((1+λ)n).

Here u is a fixed vector in [0,1]ⁿ, Gᵢ is a membership bit, and
Z(u,G) uses u in place of p. This statistic is in [0,1]. It is
continuous in the prior by compact minimisation of a continuous
function. Add g(x) with positive summable weights of total at most
one to the normalised potential W/n in HARD_SPLITS, enumerating
all pairs of rational piecewise linear profiles and all such λ.
The ceiling constant 9 there can now be 11.

Evaluate each child's objective at the corresponding coordinates
of a common parent minimiser. Couple by using the same label coins.
Changing G into Y affects only labels where their bits differ,
so changes expected rank by at most E |G △ Y| in total and the
unscaled sum of squared penalties by at most the same amount.
The sum of slice ranks for the original mask is at most its parent
rank. Taking conditional minima only helps. The tower law therefore
gives

    E ∑ⱼ mⱼ xⱼ ≤ nx + E |G △ Y|.

This bound is uniform in λ and the profile. It is exactly the upper
drift bound needed in the hard-split calculation. For every fixed
statistic that calculation gives E ∑ mⱼ |xⱼ−x| = o(n).

### Recovering the actual sampling law

Write V = ∑ pᵢ(1−pᵢ), and let R be the expected rank of Z(p,G)
divided by n. The squared loss decomposes into V + ∑(uᵢ−pᵢ)².
Changing u changes expected rank by at most b ∑|uᵢ−pᵢ| by coupling.
Using b z − λz² ≤ b²/(4λ) for each absolute difference z gives

    0 ≤ R − [(1+λ)x − λV/n] ≤ b²/(4λ).

The same holds inside every child with its conditional law.
For fixed λ the weighted absolute deviations of both x and V/n
are o(n). The triangle inequality therefore bounds
limsup E ∑ mⱼ |Rⱼ−R| / n by b²/(2λ). Let λ grow. Uniform
approximation by rational piecewise linear functions now extends
the conclusion to every fixed continuous profile pair.

Here Rⱼ uses the conditional marginal qᵢ of the local answer bit
before solving its slice. To recover (1), couple the actual sample
to these child samples. For Lipschitz profiles the expected total
number of changed labels is at most

    E |G △ Y| + b ∑ᵢ E |pᵢ − qᵢ| = o(n)

by the posterior squared-drift bound and Cauchy–Schwarz. Uniform
approximation again suffices for continuous profiles. Hence the
expected sum of actual slice ranks is nR + o(n), proving (1).
For common rates all rank curves are 1-Lipschitz by coupling.
A fixed finite grid followed by a vanishing mesh proves (2).

## Checks

[ReleaseGap.lean](../../LinearMatroid/ReleaseGap.lean) proves the binary
identity with greedy rank tests, directional error accounting under
refinement, and the penalty and transfer arithmetic. The induction
over partitions, probability arguments and extremal application
are written proofs. [The reference test](../../scripts/check_release_gap.py)
checks both directions on 2,000 random multislice binary and Vámos
cases and the exact formula for every split and three-way assignment
on a fixed order of the eight Vámos labels.
