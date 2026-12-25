# From log log factors to linear: what the entropy bill cannot avoid

Working notes from a second reader, written against cb716e4, after
[CHANNEL_SPLIT.md](CHANNEL_SPLIT.md) reached O(n (log₂(2L))^13).
Pen and paper only. Labels as in [SQRT_BARRIER.md](SQRT_BARRIER.md):
"derived", "sketch", "dead". Independent audits of CHANNEL_SPLIT,
STOPPED_PATHS and the score-window foundations are running separately
and are not reflected here.

Write L = 1 + log₂ n, b = log₂(2L), and for a node θ = T/m,
B = log₂(2/θ).

## 1. Where the remaining factors sit

In the [stopped-path algorithm](STOPPED_PATHS.md) the comparison cost
is O(n + H(paths)). The path entropy is the sum of the split entropies
T that the client actually uses. The proof bounds it by progress,

    T ≤ O(B² E u)      or      T ≤ O(B^13 g),

and both progress sums are O(n). Sorting blocks and leaves adds O(nb).
Nodes with θ < 1/L cost O(n) bits in total, and nodes with θ bounded
below pay only constants. So every logarithm comes from nodes with

    1/L ≤ θ ≤ θ₀,

for a small constant θ₀, where the split is nearly known.

## 2. One factor B is intrinsic to paying by entropy

(Derived for the accounting, not as a lower bound for the problem.)

At a node let qᵢ be the minority probability of label i's side and
V = ∑ qᵢ(1−qᵢ) the **deviation mass**. A label with minority
probability a costs H₂(a) ≈ a log₂(1/a) bits but deviates only with
probability a. A deviation can move that label's win probability by
at most a constant. So in a node whose entropy sits on rare
independent deviations,

    T ≈ V log₂(1/a),        g ≤ O(V),

and prediction need not apply. The ratio T/(g + u) is then about B.
A whole prior of this kind: every label deviates from its likeliest
path at about one of its L levels, uniformly. The path entropy is
log₂ L per label, the variance budget is O(1) per label, and the
entropy bill is Θ(n log log n) whatever the constants in the local
theorem. The simulator pays this because it locates every label
exactly. Any proof that follows all unpredicted labels to their
leaves and pays the entropy of doing so has this floor.

So a linear bound cannot come only from sharpening the exponents in
CHANNEL_SPLIT. Labels have to stop **before** their deviations are
located.

## 3. Labels that follow their likeliest path

(Sketch. It combines two existing notes and has not been written out.)

For a label i let Dᵢ be the sum of its minority probabilities along
its path, with the likeliest side recomputed from the history at each
level. It follows the likeliest path throughout with probability at
least exp(−2Dᵢ) when all qᵢ ≤ 1/2. The labels that do so are in a
known relative order at leaf resolution. Given their identities, a
subset costing at most n bits, their order has no entropy.

[Hidden chain search](HIDDEN_CHAIN.md) recovers a certified sorted
chain from such a description, and the [chain probe](CHAIN_PROBE.md)
then predicts membership on a certified chain C with at most 4n/b′
wrong bits for b′n comparisons. If a fraction ε of the labels have
Dᵢ ≤ D₀, the chain has expected size at least ε exp(−2D₀) n, and
b′ = O(exp(2D₀)/(εδ)) gives error rate δ on the chain at linear cost.
The constant is poor but fixed.

This would dispose of every prior in which a constant fraction of the
labels have bounded total deviation mass, including the one in
section 2. The stopped-path algorithm pays log log n on those.

Points to check before relying on this. Leaves have L² labels, so
"known order" is at leaf resolution only. The chain must be certified
at cost O(n), which is what HIDDEN_CHAIN claims for an O(n)-bit
description. The statement there is phrased for a record sequence and
needs restating for a single prior and a fixed δ.

## 4. What is left

After section 3 a hard prior has Dᵢ → ∞ for almost every label,
while the variance budget is still O(1) per label. So almost all
deviations move the win probabilities very little. Two remarks.

* (Derived.) They cannot simply be ignored. Misplacing a label at a
  deviation costs errors in proportion to |Δp|, while the budget
  bounds ∑ Δp². With D deviations per label, ∑ |Δp| can be n√D.
* (Sketch.) Deviations that move nothing are exactly what the
  block-prediction lemma handles when they are first-order correlated
  with other labels. The uncovered case is again many weak,
  uncorrelated effects, the parity-like shape of SQRT_BARRIER §3 and
  the weak-coupling shape of §6.

A plausible route to a linear bound is therefore a three-way split at
each scale: predictable blocks (CHANNEL_SPLIT), likeliest-path
followers (section 3), and variance drop. What is missing is a
version of the local theorem whose hypothesis and conclusion are
stated in deviation mass V and not in entropy T, so that the factor B
of section 2 never enters, together with a path simulator charged
O(1) per **relevant** deviation.

## 5. Why block solves by recursion do not close the induction

(Derived.) Blocks have size up to K = (C₀/θ)^10 and are sorted at
log₂ K = O(B) per label. Solving them with the algorithm itself does
not help inside an induction of the form cost ≤ C·W. A label moved
into a recursive block is not removed from W, and an exact solve costs
more per label than a predictor saves. Used outside the induction it
gives a recursion t(n) ≤ c₁ t(polylog n) + c₃ for the per-label cost,
that is n·2^(O(log* n)), but only once the entropy bill itself is
linear. So this is not the bottleneck.
