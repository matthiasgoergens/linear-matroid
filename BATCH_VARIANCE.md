# Sum the variance drops across a batch of levels

**Theorem (written proof).** For every matroid on n labels a Las
Vegas algorithm finds a minimum basis with expected comparison cost

    O(n L^(3/4) (log₂(2L))^(3/2)),       L = 1 + log₂ n,

on every input. Break ties by public ID. This improves the
[39/40 exponent](SUBSORT.md). All structural searches are free.
The algorithm uses minimax on comparison trees and has no claimed
efficient RAM implementation.

Three changes matter. We learn the **exact** ordered buckets at
the end of a batch. This lets us add the variance drops from all
preceding levels. When an uncertain split gives little information
about winners, [variable-width prediction](SCORE_WINDOWS.md) gets an error
bound proportional to the number of labels removed. Finally repair
uses a general comparison solver at its leaves.

## 1. Budget and repair

For every prior on strict orders let D be the minimum expected
comparison count of a deterministic tree correct on every order.
Let pᵢ be the membership probabilities of the true optimum, and put

    W = n + ∑ pᵢ(1−pᵢ),     b = log₂(2L),    F(L) = L^(3/4) b^(3/2).

Conditioning on T saves E∑(Pr[i wins | T]−pᵢ)² in W. Once the
pieces are known the conditional potentials add over disjoint
pieces. Changing the answer by e expected membership bits costs
at most e in W since x(1−x) is 1-Lipschitz.

Up to any size ceiling, maximise D/(W F(L)) over matroids and
priors on nonempty inputs. Call the maximum R. It exists by
finiteness of pruned comparison trees and continuity. Suppose R
is unbounded and take maximisers with R tending to infinity, hence
also n tending to infinity. On the current maximiser, for **every**
matroid of size m ≤ n there is an always correct randomised solver
costing at most (5/4) R F(L)m in expectation on each order, by
finite minimax and W ≤ 5m/4 at size m. This is a bound from the
definition of R, so even a call of the original size is permitted.

Given a prediction on m labels with e expected bit errors, repair
it exactly for expected cost

    O(R m + R F(L) b e).                                       (1)

Indeed use the [shared-sample recurrence](SQUARE_REPAIR.md#sizes-and-cost)
with costs in units of a constant times R, for R ≥ 1. Use parameter
P = 4F(L) in place of the logarithmic sorting budget and the
ceiling solver at the leaves. The leaf cost is at most P/2 per
label. At height j+1 with D₀=2 and Dⱼ₊₁=Dⱼ², sample at rate
1/(4Dⱼ). The four children total at most m/(2Dⱼ)+8Dⱼ e labels
in expectation and at most 2e expected errors. The usual bound
(2+P/Dⱼ)m + 24(2^j−1)Pe at height j follows by substitution
up to the first Dⱼ ≥ P. Then 2^j = O(b), giving (1).
This uses fresh coins and the linear expected comparison filters
from [set maxima](THEORY.md#verification-and-sampling).

## 2. Learn exactly as many levels as the entropy allows

Let k = ⌈L^(1/4)/b^(3/2)⌉. Bisect the true order by count, and let T_j
be the ordered label sets at depth j, determining all earlier sets.
Stop at the first d ≤ k with H(T_d) ≥ n, or at k if none exists.
The depth is a deterministic function of the prior. Since each
level adds at most n bits, H(T_j) ≤ 2n for every j ≤ d.

Any one such T_j can be obtained for O(n) expected comparisons.
Use the [anchor procedure](SUBSORT.md) with
maximum bucket size a = ⌈n/2^j⌉ and sample rate 1/a. After sorting
anchors and locating nonanchors, each anchor has a known exact
position. The required boundaries are fixed by count and spaced
at least a−1 apart. In a gap of size g there are at most
1+g/(a−1) requested cuts. Use linear selection per cut and assign
the resulting pieces and anchors to their buckets. This costs
O(g+g²/a) for a ≥ 2, with linear total expectation as before.
For a = 1 all labels are anchors. The result is exactly T_j.

If H(T_k) < n, learn T_k and solve its ordinary ordered slices
under the priors conditional on T_k. Their log sizes are at most
L−k+1. The difference F(L)−F(L−k+1) is bounded below by a positive
constant for large L, by the derivative of the power factor alone.
Expected child potentials sum to at most W. Thus we save Ω(Rn)
against the record cost R W F(L), paying only O(n). This contradicts
unbounded R. The same argument works if the first crossing is at k.

## 3. If the entropy budget fills up

Suppose H(T_d) ≥ n. At each level j < d, condition on T_j alone.
Every size-m piece is its ordinary interval minor. Its optimum is the
restriction of the true basis, by greedy. Write A for the early half,
θ = H(A)/m in this conditional prior, and g for the expected sum of
squared changes of its membership marginals on learning A. Sums over
nodes below include expectation over T_j. The chain rule gives

    ∑ mθ ≥ n,     ∑ m = dn ≤ kn.

Discard nodes with θ < 1/(4k) from this accounting, losing at most
n/4 entropy. For the rest ℓ(θ) = log₂(2/θ) = O(b). Call a remaining
node informative if

    g ≥ c m θ⁴ / b⁶,

for a sufficiently small absolute c > 0 to be fixed below.

**Informative nodes carry at least n/4 bits.** The entropy cutoff gives

    ∑ g ≥ Ω(n/(k³ b⁶))

over these nodes, since θ⁴ ≥ θ/(4k)³ on each one. Learning T_{j+1}
instead of just a local A can only increase the expected squared
change conditional on T_j. The node coordinates at a level are
disjoint. The total variance drop on learning T_d therefore pays
the entire sum by telescoping along the nested information T_j.
Learn just T_d and solve all its slices conditionally. The saving
is Ω(R F(L)n/(k³ b⁶)) = Ω(Rn), again against O(n) overhead.
No query transcripts from intermediate levels have to be reproduced.

**Otherwise** the remaining noninformative nodes carry at least n/2
bits. Choose one fixed j < d at which their expected total size is
at least n/(2k). Learn T_j, ignoring any additional information in
the transcript. Recurse exactly on all other pieces with the
conditional comparison trees. The selected pieces use the following
procedure.

## 4. Take out many small blocks on that one level

On a selected piece the optimum fills A to rank. By Cauchy–Schwarz
the expected slack relative to its prior marginals is at most

    √(mg) ≤ √c m θ² / b³.

Apply the [variable-width prediction](SCORE_WINDOWS.md). It removes a fraction
v ≥ Ω(θ/ℓ(θ)) ≥ Ω(1/(k b)) into small blocks of size O(k b).
The expected number of wrong bits in the combined prediction is

    e ≤ O(√c vm/b).

Choose c so small that e plus the error-dependent cost in (1)
divided by R F(L) is at most vm/4. This is uniform in all nodes.

Sort the small blocks. Fix their predictions and solve the remaining
minor with its tree conditional on those predictions. Its expected
potential is at most the original local W minus vm plus e by total
variance and the residual error estimate in the window proof.
Repair by (1). The overhead O(Rm) and
the O(vm log(2k b)) small-block sorting cost together fit within
R F(L) vm/4 for large n, since F(L)/(k b) tends to infinity.
The net saving per selected piece is at least R F(L) vm/2.
Thus the total expected saving is

    Ω(R F(L)n/(k² b)) = Ω(Rn),

which more than covers the O(n) comparison cost of learning T_j.
If j = 0 the selected piece is the entire input, and the local
rule still removes a positive fraction.

Every case contradicts the record equality for R tending to infinity.
The resulting bounded ratio and finite minimax give the claimed
worst-input expected bound. All zero-probability histories may use
sorting. Randomised strategies give upper bounds on D by averaging,
since all branches are correct and repeated queries can be pruned.

The argument leaves the linear comparison question open. In
particular the fourth power in the informative-node test costs a
factor k³ in combining levels. The proof is distributional and
does not assume that any real weights are random.

## Checks

[Lean](LinearMatroid/MaskEntropy.lean) proves the mixed forecast
inequality given the one-step inequalities, grid absorption and
the fourth-power cutoff. [Exact rational tests](check_mask_entropy.py)
check all masks in small examples for both forecasts. The entropy,
minimax and asymptotic arguments remain written proofs.
