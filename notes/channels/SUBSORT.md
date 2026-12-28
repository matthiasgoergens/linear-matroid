# Beating sorting for arbitrary matroids

See the [stronger bound](BATCH_VARIANCE.md) and its [refined mask lemma](SHARP_MASK.md).

**Theorem (written proof).** On every fixed input, a Las Vegas
algorithm finds a minimum basis of any n-element matroid using

    O(n (1 + log₂ n)^(39/40))

expected weight comparisons. Structural computation is free.
Break ties by public label ID. This argument uses nonuniform
comparison trees and gives no efficient RAM implementation.
The exponent is chosen for slack. The linear bound remains open.

The idea is to batch many levels of median recursion. If the
partitions have low entropy we can discover the buckets together.
Otherwise one level contains considerable entropy. Either revealing
it changes our beliefs about the answer, or the [mask entropy
lemma](MASK_ENTROPY.md) lets us take out many small subproblems.

## Distributional induction

Fix any prior on strict orders. Let G be the optimum, pᵢ the
membership probabilities, and set

    V = ∑ pᵢ(1−pᵢ),       W = n+V,        L = 1+log₂ n.

Prove by strong induction for n ≥ 1 that there is an always correct
tree with expected cost at most C W L^(39/40) for an absolute C.
Randomisation within the induction is fine since averaging gives a
deterministic tree of at most that expected cost. On any zero-prior
branch finish by sorting. All the inductive trees may ignore extra
information from previous calls. Use the marginal prior given just
the stated conditioning data. No independence between children is
assumed. Empty instances are free.

Conditioning on information T decreases V in expectation by

    E ∑ᵢ (Pr[i ∈ G | T] − pᵢ)².

For a known partition, potentials of the conditional answer pieces
add exactly, since V is coordinatewise. Replacing G by a prediction
Y increases the sum by at most E|G △ Y|, since x(1−x) is
1-Lipschitz on [0,1]. These statements apply also after conditioning.

Put z = L^(−1/40), k = ⌈1/z⌉. Assume n large enough for all estimates
below. Smaller sizes are covered by increasing C and sorting.
Bisect the actual order by count for k levels. Let T_d be the
ordered sets at depth d. They determine every earlier level.
Each node has the ordinary slice matroid obtained by contracting
everything earlier and restricting to its labels. Its true answer
is G intersected with those labels, by greedy.

## Case 1. H(T_k) < 2zkn

Find certified consecutive groups of size at most b = ⌈n/2^k⌉
in expected O(n+H(T_k)) = O(n) comparisons. The groups need not
equal the proposed ones. This is [bucket advice](../entropy/BUCKET_ADVICE.md)
with no deletions. For clarity, here is the argument in this case.

Sample independent anchors at rate 1/b. Insert the anchors into
a sorted chain, then locate every other label among them. At each
step compare to an anchor with posterior probability in [1/4,3/4]
of preceding the current label if possible. Otherwise some slot
has probability at least 1/2, so test its two boundaries. The latter
attempts cost O(n) in expectation by conditional success probability.
Every balanced comparison has answer entropy at least H₂(1/4).
Given T_k its answer is determined unless both labels are in one
bucket. The expected sum of these conditional collision probabilities
is at most n, since balanced comparisons are distinct, touch an
anchor, and a bucket of size s contributes at most s(s−1)/b such
pairs in expectation. Apply the chain rule conditional on the
independent sample. The number of balanced queries costs O(n+H(T_k)).
Finally refine each gap of size g into groups by repeated linear
selection at cost O(g+g²/b). The expected sum is O(n), since each
position lies in a nonanchor run of expected length at most 1+2b
by geometric tails. Keep anchors as singletons.

Recurse on the resulting ordered slices. Expected child W sums to
at most W. Each child logarithm is at most L−k+1. By concavity the
saving in the power of L is at least (39/40)(k−1)z, bounded below
by a positive constant. This pays the linear overhead for large C.

## Case 2. H(T_k) ≥ 2zkn

By the chain rule choose d < k with H(T_{d+1} | T_d) ≥ 2zn.
Learn T_d by ordinary median selections for O(kn) comparisons.
Condition only on its sets. For each size-m node let A be its
early half. Its entropy is evaluated in this conditional prior.
Call the node high if H(A) ≥ zm. By subadditivity and H(A) ≤ m,
the expected total size of high nodes is at least zn.

Use the following rules. In the first two rules actually learn
the early half by selection and recurse on the two exact slices.
This ensures strict size decrease even if d = 0.

* For an ordinary node (not high), spend O(m) overhead.
* In a high node let g be the expected squared movement of the local
  answer marginals upon revealing A. If g ≥ z³⁶ m, spend O(m)
  overhead and save at least C z³⁶ m L^(39/40) in the induction
  budget, by the variance identity.
* In every remaining high node, let p denote the local marginals.
  The local answer fills A to rank. Thus

      E[r(A)−p(A)] = E ∑_{i∈A}(Pr[i wins | A]−pᵢ) ≤ √(mg) ≤ z¹⁸ m.

  Apply the [mask entropy lemma](MASK_ENTROPY.md). Sort the small
  blocks at cost O(m log(1/z)), recurse just on the residual block,
  and combine to predict Y. The residual has size at most m−zm/2.
  With e = E|Y △ G_local| = O(z⁵ log(1/z))m, its potential is
  at most W_local−zm/2+e. Indeed all removed coordinates contribute
  at least one to W and the residual bit variances change by at
  most e. This saves at least C zm L^(39/40)/3 for small z.

  Repair the prediction exactly. Use one level of [shared sample
  repair](../repair/SQUARE_REPAIR.md#sizes-and-cost) at rate z^(5/2) and
  **sort** its four live problems. The filters use O(m) expected
  comparisons and the expected total live size is at most
  2z^(5/2)m + 2e/z^(5/2). The repair therefore costs

      O(m + m L z^(5/2) log(1/z)) = o(m z L^(39/40)),

  since L^(39/40) = zL. This and the small sorts are paid out of
  this node's saving alone. There is no induction on a repair call.

After those private expenses every high node saves at least
C z³⁶ m L^(39/40)/6. Summing, the expected saving is at least

    (C/6) n z³⁷ L^(39/40) = (C/6) n/z².

This pays O(kn) for the initial levels and remaining selections.
The expectations of the node potentials before applying the rules
sum to at most W. This completes the induction.

## Return to worst-case inputs

For each matroid the game between strict orders and correct
deterministic comparison trees is finite after pruning repeated
queries. The distributional bound holds for every prior and
W ≤ 5n/4. Finite minimax gives one distribution on correct trees
with the claimed expected bound on **every** order. It can be found
using just the unweighted matroid by enumerating orders and trees
and solving a finite rational game. This step requires no oracle for
an unknown input distribution.

## Dependencies and scope

The proof uses the [block resampling argument](../rivals/SLACK_GRAPH.md),
[local cut prediction](../cuts/LOCAL_CUT.md), the [four repair corners](../repair/SQUARE_REPAIR.md)
and the [set maxima comparison bound](../../THEORY.md#verification-and-sampling).
The [account in Pettie and Ramachandran, §1.1](https://web.eecs.umich.edu/~pettie/papers/random-mst.pdf#page=4)
states the randomised set maxima bound of Goddard et al. For at most
m sets on at most m keys it supplies linear expected comparison filters, including
when the current basis and the sets depend on earlier comparisons.
Use fresh random coins conditional on those earlier choices.

This is a mathematical argument. [Lean](../../LinearMatroid/MaskEntropy.lean) checks
the two alternative costs, their mixture, decoding and mistake
accounting for the block forecast, and local variance and budget
inequalities. The distributional induction, entropy and calibration
arguments and minimax step have not been formalised.
No claim about priority is intended.
