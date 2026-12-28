# Grow blocks when Gaussian comparison fails

Use the [Gaussian representation](HEAT_WINDOWS.md#1-put-the-labels-in-euclidean-space)
of a random mask A=f(Z) on m labels with N listed bits of Bayes
error at least q given preceding listed bits. Let p be the actual
winner marginals, s=E rank(A)−p·E A.

**Lemma.** For fixed q,δ>0 and sufficiently small c, if s≤cN we can
choose P≥N/2 labels and predict their membership with ≤δP/2 mean
total errors by sorting disjoint blocks on them in O(P log(2m/N))
comparisons. No deterministic mask coordinate is selected. The
blocks are chosen before seeing real weights.

The [earlier proof](TWO_RADII.md) paid for extreme fluctuations among
distant labels. Here an outsider arriving near a centre is useful.
We can restart with the conditional mask law that made it arrive.
The actual order prior stays fixed.

## The experiment

Keep the original centre vectors as fixed sites. Their distances
from zero and each other are at least a=2φ(0)q by their innovation
coordinates. We change f. Write vᵢ=E[Z fᵢ(Z)] and s' for the current
vectors and slack. In round j starting at zero take

    M=a/(100(j+1)²),    r₀=0,    r_{j+1}=rⱼ+4M.

Thus rⱼ<a/8. Take up to 2^j labels in each closed radius-rⱼ ball
around a site, filling the cap whenever possible. These blocks
contain P labels altogether. Initially P=N. A deterministic bit
always has vector zero and cannot enter a ball.

Use t=η M² with η small. For 0≤z≤t and independent standard normals
X,Z consider the representation conditional on X

    f'(Z) = f(√z X + √(1−z) Z).

Its vectors are v'ᵢ=√(1−z) Vᵢ(z) by density differentiation with V
as in [heat interpolation](HEAT_WINDOWS.md#2-a-short-gaussian-interpolation).
The expected new slack is s' by averaging. Call a selected label bad
when ‖Vᵢ−vᵢ‖>M. By (1) there with moment order one the expected
number B of bad selected labels is ≤εP for any prescribed small
ε>0 by taking η small. Good selected labels remain inside their
expanded balls since ‖vᵢ‖≤1 and z≤M.

For each block D count unselected labels whose new vectors are in
its expanded ball, capping the count at |D|. Let J be the sum.
This includes labels left behind by the old cap. With the doubled
cap the new population satisfies P'≥P−B+J. If E J>2εP for some
z, then E P'>(1+ε)P. We explain below how to continue in one such
conditional representation. Otherwise finish in this round.

## Bound the loss by counting both sides

Give selected labels in D the common vector uᵢ=M e_D in orthogonal
directions, all others zero. Use the [derivative calculation](HEAT_WINDOWS.md#3-charge-deviations-at-local-widths)
with no growing jitter. Add independent fixed Gaussian smoothing
of scale ξ>0 throughout. With H the maximum basis score, H_ξ its
smoothing, U the matrix of rows uᵢ and Y an independent normal, put

    Ψ(z)=E H_ξ(E[f'(Z) | X] + √(t−z) UY).

Twice its derivative is the expected sum over unordered pairs of

    Lᵢₖ (‖Vᵢ−Vₖ‖² − ‖uᵢ−uₖ‖²),

where Lᵢₖ≥0 is minus the mixed Hessian entry after averaging over
Y and the fixed smoothing, conditional on X. For a block D and any
label i, the sum of Lᵢₖ over k on the opposite side of D from i
is at most 1/(M√(t−z)). Indeed by zero row sums and the signs
this is the absolute derivative of the smoothed inclusion probability
of i along the indicator of D. Differentiate the density of Y_D
using that the probability is in [0,1] and E|Y_D|≤1.

Only crossing pairs can lose. Charge those touching bad selected
labels to those labels, using their own block bound. Good selected
labels in different blocks have gradient distance at least
a−2rⱼ−2M>√2 M. A losing pair from a good selected label to an
unselected label requires gradient distance below M. The unselected
vector v' therefore lies in the expanded ball by the triangle
inequality and z≤M. For each block sum these losses using either
the inside rows or the arriving outside rows, whichever are fewer.
This gives precisely the cap defining J. Each deficit before
weighting is at most 2M². Consequently

    Ψ'(z) ≥ −M E[B+J]/√(t−z) ≥ −3εMP/√(t−z).

Integrating, letting ξ go to zero by Lipschitz continuity and using
Jensen at t gives a mean gap at most s'+6εMP√t at zero relative
to the score of an independent actual winner basis. Conditioning on
the signs of Y and applying [score windows](HEAT_WINDOWS.md#4-recover-decisions-from-a-mean-gap)
at common width √(2t/π) M on selected labels gives expected errors
at most 6(s'+6εMP√t)/(√(2t/π) M). Only selected labels can be
active. Choose ε sufficiently small for δ, then η as above.

## Restart without losing the slack budget

In a growing round the expectation of N+s_new/c equals N+s'/c.
Thus some X increases the ratio P/(N+s'/c) by a factor at least
ρ=1+ε. Choose that representation for the next round. Its law is
synthetic and requires no observation of the real order. Inductively

    P ≥ ρ^j N/2,       s' ≤ 2c P/ρ^j.

As P≤m there are O(log(2m/N)) rounds. Since M√t is a fixed positive
constant times (j+1)^−4 and sup_j (j+1)^4/ρ^j is finite, choosing
c sufficiently small makes the error bound at termination at most
δP/2. Sorting the final blocks costs O(P(j+1)) comparisons. Only
this last round uses real weights.
