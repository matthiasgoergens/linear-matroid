# A different score window for every block

The [switch argument](MASK_SWITCH.md) controlled winner counts at all
block prices simultaneously. Here we use that inequality to predict
**which labels win**, using comparisons only inside the corresponding
blocks. Neither sampled bases nor a coupling are needed.

## Weighted prediction theorem

Fix a matroid M, a random mask A, and the components D and prices a_D
from [block switching](MASK_SWITCH.md) at threshold 0 < t ≤ 1. Put

    cᵢ = Pr[i ∈ A],       f(B) = E r(A) − c(B).

Let G be the minimum basis for any actual order. There is a random
choice of one ordinary matroid per positive-price block, independent
of the actual order. The union Y of their minimum bases satisfies

    E ∑_D a_D |(Y △ G) ∩ D| ≤ 720 f(G)/t.                       (1)

Zero-price blocks need no prediction. We can sort each desired block
or use any solver there. For a prior on orders the choices can be
fixed to attain the corresponding mean bound.

### Charge all signed perturbations to one budget

Set w_D = t a_D/96. For any signs σ_D let hᵢ=cᵢ+σ_D w_D for i in D.
Choose a basis H maximising h. The count inequality (2) in
[block switching](MASK_SWITCH.md) gives

    h(H)−h(G) ≤ f(G)−f(H) + (f(G)+f(H))/4 ≤ 5 f(G)/4.           (2)

For L(U)=r(U)−|U ∩ G|, this gap equals the integral of L({i:hᵢ>z})
over all real z. Indeed H fills every such prefix to rank. This
identity also holds with ties and negative scores.

### Solve at one height

For a height z let S consist of labels with cᵢ−w_D>z and let S ∪ F
consist of labels with cᵢ+w_D>z. Think of S as already processed,
F as active, and the rest as still to come. In the minor N=(M/S)|F
use the nonempty fragments D ∩ F as blocks.

Stably promote S, then move F just after S. The first move costs
2L(S) bits. The number of winners in S ∪ F cannot drop in that move,
so the second costs at most 2L(S ∪ F). The new answer inside F is
the optimum of N. The [local cut](../cuts/LOCAL_CUT.md#local-construction)
using both unpadded primal pools predicts that optimum with at most
3K more bit errors, where K is the maximum connectivity in N of
a union of fragments. Write E(z) for the number of wrong active
bits relative to G. Thus

    E(z) ≤ 2L(S) + 2L(S ∪ F) + 3K.

Choose each original block independently with probability 1/2 and
let U be the selected part of F. For connectivity λ in N,

    K ≤ 2 E λ(U).

Take a maximising union X and put V=U △ X. By disjoint subadditivity,
K ≤ λ(U−V)+λ(V−U). By submodularity on U and F−V and symmetry,
this is at most λ(U)+λ(V). Both have the same law.

Expanding the contracted ranks and cancelling the counts gives

    λ(U) = L(S ∪ U) + L(S ∪ (F−U)) − L(S) − L(S ∪ F).

Consequently E(z) ≤ 12 E L(S ∪ U), dropping two nonpositive terms.
For each set of selected blocks, S ∪ U is precisely the prefix in
(2) with plus signs on those blocks and minus signs elsewhere.
Use the same signs at all heights in the analysis. Integrating gives

    ∫ E(z) dz ≤ 15 f(G).                                      (3)

### Convert the integral to a comparison algorithm

For each positive-price D take a periodic grid of spacing 2w_D
with uniform offset on [0,2w_D). Every label of D is active at
exactly one grid point, since its interval is [cᵢ−w_D,cᵢ+w_D).
At those points keep **only** the local solve for D's fragment.
The fragment matroids for D form a direct sum. Choosing minors by
a maximum cut and public tie-breaking uses no actual keys. We need
not solve the other fragments to know which minor to use on D.

The expected number of errors on D is the integral of its active
error count divided by 2w_D. Multiplication by a_D cancels the
varying widths. Summing and using (3) gives (1). All choices are
finite up to the relative positions of the finitely many interval
endpoints and grid points. The scores come entirely from the prior.

## A sharper consequence for arbitrary matroids

Use θ=H(A)/m, ℓ=log₂(2/θ) and t=c θ/ℓ from [the entropy proof](SHARP_MASK.md#1-group-by-the-difficulty-of-guessing-the-next-bit).
Let s be the mean f(G) under the order prior. Since ∑ e_D ≥ 4tm
and ∑ q_D ≤ tm the total price is at least 3tm. Fix the grids to
achieve the mean bound. Discard blocks with a_D<t, losing at most
tm price. Also discard blocks whose expected error per label exceeds
720 s/(m t²), losing at most tm price by (1).
For s=0 all positive-price blocks have zero expected error.

Keep the remaining vm labels. Since a_D ≤ 1/(2|D|), we have

    v ≥ 2t,     |D| ≤ 1/(2t),     expected errors ≤ 720 v s/t².

After the small solves contract predicted winners and delete predicted
losers, then solve the remaining minor exactly. Its answer disagrees
with the original on at most one remaining label per mistaken fixing.
Indeed compare with fixing those same labels to their true answers.
Changing a deletion to a contraction can only remove free winners,
and changes free rank by at most one. The reverse operation is
symmetric. This proof allows dependent contractions. The combined
prediction therefore satisfies

    E |Y_full △ G| ≤ 1440 v s/t² = O(v s ℓ²/θ²).               (4)

The residual minor depends on the small answers. Condition on them
when choosing its comparison tree. By total variance the mean
potential of the true residual bits under this conditioning is at
most their original potential. The 1-Lipschitz variance function
charges at most the mean error to switch to the minor's answer.

The old [single-band lemma](SHARP_MASK.md) lost another factor ℓ
in (4). The [scale argument](MASK_SCALE.md) now uses (1) with a different
price calculation to remove the log-log loss in the [batched bound](BATCH_VARIANCE.md). The general linear bound remains open.

## Verification

[Lean](../../LinearMatroid/ScoreWindows.lean) proves the symmetric difference
cut inequality from symmetry and submodularity, the signed gap and
active error arithmetic, and the one-fixing rank bound. The integration
and comparison-tree arguments are written proofs.
[Exact checks](../../scripts/check_score_windows.py) allow arbitrary integer scores
and widths, including zero. They enumerate all signs and individual
grid offsets, testing the integrated bound against the actual signed
gaps and checking the residual prediction on binary and Vámos examples.
