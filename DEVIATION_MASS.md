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

**A concrete prior.** (Derived, added at 9546784 where
[CHANNEL_RAMPS](CHANNEL_RAMPS.md) reaches O(n b).) Take n/2 parallel
pairs. In the home order the two labels of a pair are adjacent, with
a fair coin for which comes first. Independently with probability 1/2
each label is then displaced, up or down by a fair coin, by a distance
2^J with J uniform on the L scales, landing at the mirror position in
the sibling subtree. So each label leaves its home path at a uniform
level with probability about 1/(2L) per level.

* Exact cost: n/2 comparisons, one per pair.
* At a node of the client, T ≈ (m/2L) log₂ L while g ≈ m/(4L), since
  a displaced label and its partner are both decided by its direction
  unless the partner moved the same way. So g/T ≈ 1/(2B). The node is
  informative for every small c and is charged O(B g).
* The block rule cannot help. Partners disagree on the mask with
  probability about twice their own minority probability, so they
  are never in one block.
* Summing, the path entropy is n log₂ L/2 + O(n). Any client that
  asks every undecided label for its branch pays Θ(n log log n) here.

So the bound of CHANNEL_RAMPS is tight **for this client** on a prior
of exact cost n/2.

**Against 5386b69.** [CHANNEL_RETENTION](CHANNEL_RETENTION.md) reduces
everything to the bill D, the split entropy of nodes above density
1/L with g > cT/B, and states necessary conditions for D = Ω(nb)
"without any assertion that such priors exist". For the bill of this
client they do exist. The displaced pairs have θ ≈ log₂(2L)/(2L),
which is below L^(−α), and g/T ≈ 1/(2B) at every level, which lies
between c/B and K/b. So D = Θ(nb) here.

**Against dd435bd.** The keys of the displaced pairs are independent,
with the coin inside a pair realised by an independent jitter. So
[PRODUCT_EXACT](PRODUCT_EXACT.md) solves this prior in O(n). A prior
that defeats both methods must be correlated.

(Sketch here. An independent reader has since computed it for L from
2⁴ to 2¹⁶⁰, see the sixth audit in
[AUDIT_POLYLOGLOG](AUDIT_POLYLOGLOG.md): gB/T tends to 1/2, the slack
is V(t)/2, z is 1 or 2, and Q is about h/100 with h of order B.)
They also meet the two conditions of [CHANNEL_RANGE](CHANNEL_RANGE.md). The mask bits are
independent, so the posterior covariance is diagonal and the ratio z
stays bounded. A rare bit with prior a keeps expected posterior
variance about a until time about 2 ln(1/a), so the admissible
interval with small enough integrated slack has h of order B. Over
that interval the energy-weighted posterior variance moves through
about h/ln 4 dyadic scales, so no short window of spectral indices
holds a fixed fraction of it and Q is of order B.

The consequence for the programme: sharpening the local theorem for
this block rule cannot remove D. The client has to change, or the
blocks have to see exchange partners whose masks are independent.
[GHOSTS](GHOSTS.md) is one proposal for changing the client.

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

## 6. The two sorting terms are not a floor

Written against d17492c, where [the assignment proof](CHANNEL_ASSIGNMENT.md)
gives O(n b³). (Derived from statements in the notes, not audited.)
[STOPPED_PATHS](STOPPED_PATHS.md) says that even a perfect local
theorem "still costs O(n log log n) from local sorting and the final
intervals". Both terms can be replaced by recursion, and the recursion
can stay on the distributional side of the minimax step, so no repair
factor multiplies at each depth.

Let Π(n, δ) be the least per-label expected cost of a predictor with
at most δn expected wrong bits, maximised over matroids on at most n
labels and over priors. It is nonincreasing in δ.

* **Leaves.** A leaf is an interval minor on O(L²) labels, and given
  the client history its order has a posterior law. Run a predictor
  for that law with error rate δ′ in place of sorting. Its comparisons
  are ordinary comparisons made after every path has ended, so the
  path lemma counts them once. Its wrong bits are wrong fixings at a
  node, which the client's error argument already sums.
* **Blocks.** By the [weighted prediction theorem](SCORE_WINDOWS.md#weighted-prediction-theorem)
  the prediction on a block is the union of the minimum bases of
  ordinary matroids fixed without looking at keys, "or use any solver
  there". The band proof keeps one width and one grid per block, so
  its fragments form a direct sum on at most K = (C₀/θ)^10 labels.
  Run a predictor for the conditional law of the block order. This
  costs Π(K, δ′) per label where sorting costs log₂ K, and adds δ′u
  wrong bits. (The per-label grids of HEAT_WINDOWS §4 would not allow
  this. Overlapping fragments there need the sorted block.)

A label is either predicted in a block or reaches a leaf, never both.
With E(n, δ) the per-label entropy bill at the top scale,

    Π(n, δ) ≤ E(n, δ) + Π(polylog n, δ/8) + O(1).

The O(1) is the anchor sort and can be made O(1/L) with n/L² anchors,
at the price of leaves of size L³. The error rate has to shrink down
the recursion and the constants in E depend polynomially on 1/δ, so
log* n levels cost 2^(O(log* n)) in the worst case. Hence

    Π(n, δ) = O(E(n, δ)) + 2^(O(log* n)).

At d17492c this changed nothing, since E = b³. With CHANNEL_RAMPS
E = b, and of the four places it lists for the remaining logarithm
this removes the last two, block sorting and leaf solves. The first
two are entropy charges, T ≤ O(B g) and T ≤ O(B E u). So the target
is the entropy bill alone, and section 7 with the prior of section 2
says why that bill cannot drop for a client of this kind. A local theorem with T ≤ O(u + g) at every node
of density at least 1/L would give n·2^(O(log* n)), not n log log n.

Going from there to O(n) needs one more thing. A label delegated to
a block or leaf at every one of the log* n depths pays O(1) at each.
The charge has to be per unit of progress across all depths at once,
with a single variance budget for the whole nest. I have not tried
to write that.

## 7. The last factor is a relocation cost

(Derived for the path simulator. Sharpens section 2.)

In the [path lemma](STOPPED_PATHS.md#path-lemma) a label at node v is
tested against the deepest node w holding 3/4 of its terminal mass.
If its minority probability per level is a, then w is about 1/(4a)
levels below v. Success moves it there for two comparisons. So
**following** costs O(1) per unit of deviation mass, with no factor
log(1/a). The lemma's bound 32n + 16 H(T) hides this.

On failure the label lies in one of about 1/(4a) sibling subtrees
along the path from v to w. If the client stopped it there, the
terminal list would have O(1) bits per test and the whole simulation
would be linear. The factor B = log₂(1/a) is paid only to
**relocate** a label after a failure, by binary search over those
siblings.

So the entropy bill is O(n) plus log₂(1/a) per relocation, and a
label has to be relocated only if it is still undecided after the
failure. Two cases.

* The failure moved its win probability by a constant. The variance
  budget allows O(1) such events per label. This is the example of
  section 2 and costs O(n b) in total, whatever the local theorem.
  It is the reason an entropy-priced local theorem cannot beat
  T ≤ O(B g).
* The failure moved it very little. Then the label is still alive and
  has merely changed place. These are the weak deviations of
  section 4, and nothing bounds their number.

A linear bound therefore needs a client that can keep working on a
label known only to lie in one of k sibling subtrees. One immigrant
changes the answer of a subtree by at most one exchange, so the
subtrees can be solved without it, but the errors add up once most
labels have failed once. Deferring failed labels and reinserting
them by sampling does not help either. The reinsertion costs
log₂(1/ε) per deferred label at failure rate ε per round, and after
1/ε rounds every label has been deferred. (Dead as stated.)

What is not excluded: comparing a failed label directly with the
partners that decide it, wherever they are. In the example of
section 2 that is one comparison per pair. The current block rule
does not find these partners, because it groups labels by correlation
of their **masks**, and two partners that deviate independently have
disagreement probability about 2a, the same order as their own
uncertainty. Grouping by correlation of the **winner bits** would
find them. I do not know how to charge that.
