# Where the square root is spent

Working notes from a second reader, written against c7346c5. Everything
here is a pen-and-paper argument. Nothing was machine-checked or run.
Each item carries a confidence label. "Derived" means I wrote out the
steps and believe them. "Sketch" means the outline is here but a step
is unverified. "Dead" means I tried it and it fails.

The model is the one in [THEORY.md](THEORY.md). The matroid is known,
structural work is free, only weight comparisons cost, and the bound is
a Las Vegas expectation on every input. Write L = 1 + log₂ n.

## 0. Summary

* The all-levels harvest I set out to build is already in
  [STOPPED_PATHS.md](STOPPED_PATHS.md), in a better form. My version
  is recorded in section 1 because its failure mode explains why the
  inductive design in [BATCH_VARIANCE.md](BATCH_VARIANCE.md) cannot
  go below √L, whatever the local lemma.
* After the transfer theorem the only bottleneck is the exponent α in
  the local hypothesis g ≤ c m θ^α. Section 3 argues that α = 2 is
  already only needed for **redundant** masks, by rereading the epoch
  bookkeeping in [RANDOM_EPOCH.md](RANDOM_EPOCH.md). This is the main
  suggestion of these notes.
* Section 4 rewrites the entropy bill as a slack bill and shows it is
  O(n) for exchangeable priors. Section 5 lists two natural-looking
  tight examples that turn out not to be tight, and one conjecture
  that is false. Section 6 says what the slack counts and what a
  prior with superlinear total slack would have to look like.

## 1. Harvesting every level inside the induction (superseded)

Setting of BATCH_VARIANCE §3. T_d has been learned for O(n), so the
early half A of every node at every level j < d is known. Process
levels top-down. At a level-j node let X be the labels predicted at
coarser levels.

* (Derived.) X is a function of T_j, because the set a node selects
  depends on its state and not on ball-sort outcomes.
* (Sketch.) Put X first in the lemma's permutation. The usable entropy
  is at least mθ − |X| and g only drops under the extra conditioning.
  Discard nodes that lose more than half their entropy to X.
* (Derived.) Wrong bits add over levels and
  [one-fixing](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids)
  gives total error at most 2δ|U| for the union U.

Hence u_j ≥ c (nθ_j − 2|U_{<j}|) for each level, and either
|U| ≥ εn or the harvest stalls with

    n/(2d) ≲ |U| < εn,

the bucket bits of U explaining all but O(εn) of H(T_d).

**The stall is real.** Take n/d "wild" labels with uniform positions
and give every other label a known bucket. Each level has entropy n/d,
all of it on the same labels.

**Why the induction cannot use it.** (Derived.) In a stall we paid
Θ(n) for T_d and gained d levels of depth and at least n/(2d) removed
labels. The saving against C·W·F(L) is

    C n (d F′(L) + F(L)/(2d)) ≥ C n √(2 F F′).

For F = L^a this is of order L^(a−1/2). So any proof that pays Θ(n)
to learn T_d before deciding what to do has a ≥ 1/2, independently of
the variance threshold. STOPPED_PATHS avoids this by paying for
splits at entropy cost and stopping labels individually. On the wild
prior it stops the wild labels after one level and pays O(n) in all.

## 2. Two facts about wild labels

These came out of asking whether the wild prior is hard for the
problem and not only for the potential. They are not used below.

* (Derived, ignoring interactions between wild labels.) Let the
  ordinary labels have known ordered slices N₁ < … < N_D and let x be
  wild. Put i(x) for the first i with x in the span of N₁ ∪ … ∪ N_i.
  This is structural. One comparison of x with any element of N_{i(x)}
  decides x with error probability about 1/D. Locating x among the
  slices is never needed.
* (Derived when U and Q are independent.) For fixed order of the other
  labels, x wins exactly when it precedes its threshold element. Write
  U for the quantile of x and Q for that of the threshold, so that x
  wins iff U < Q. Comparing x with a pivot at quantile t separates the
  two posterior win probabilities by exactly

      E min(Q/t, (1−Q)/(1−t)).

  At t = 1/2 the variance drop is at least (E Q(1−Q))². The part
  Var(Q) of the variance, which depends on the order of the other
  labels, is untouched by comparisons of x with pivots.

## 3. The quadratic threshold is only needed for redundant masks

(Sketch. This rereads RANDOM_EPOCH and has not been checked against
the growing-ball constants.)

In RANDOM_EPOCH the slack at an epoch starting after j exposed bits,
with l = ⌈log₂((j+1)/T)⌉, is bounded by

    E s ≤ √(m min(1, T/(j+1)) g) = O(2^(−l/2) √(m g)),

and a failing group costs O((l+1) s) entropy. Let E_l be the surviving
entropy at epochs of index l. The proof as written therefore harvests

    Ω( ∑_l max(0, E_l − C (l+1)² 2^(−l/2) √(m g)) ).

The note then sums the losses over l and compares with T. That is
where l = 0 sets the threshold. If instead a constant fraction of the
entropy sits at epochs l ≥ l₀, the same proof succeeds whenever

    g ≤ c 2^(l₀) T² / (m (l₀+1)⁴).

At l₀ = log₂(1/θ) this reads g ≤ c mθ / log⁴(2/θ). That is the
exponent α = 1 up to logarithms.

So define the **redundancy profile** of the mask,

    τ(l) = H(A restricted to the bits after the first 2^l T random positions, given those) / T.

A node needs the quadratic threshold only if τ(l) ≲ 2^(−l/2) for all
l, in other words only if O(T) random bits already determine most of
the mask. Call such a mask redundant. A mask with τ(log₂(1/θ)) bounded
below, meaning a random half of the bits leaves a constant fraction of
the entropy in the other half, gets the linear threshold.

Consequence for the transfer theorem. In the Hölder step of
STOPPED_PATHS the informative nodes can be replaced by

    g > c mθ² max_l 2^l τ(l)² / (l+1)⁴.

The "tight regime" paragraph there then gains a third necessary
condition: for Ω(L) levels a uniform label must sit in a node with
θ ≈ 1/√L, g/m ≈ θ² **and a redundant mask**.

### What redundant masks look like

Two extreme shapes, both with T bits spread over m ≫ T uncertain bits.

* **Packets.** Groups of about 1/θ labels that fall on the same side.
  In the Gaussian picture of [HEAT_WINDOWS.md](HEAT_WINDOWS.md) the
  labels of a packet have the same vector, so
  [growing balls](GROWING_BALLS.md) absorb them and P ≈ m ≫ N. The
  final error estimate there is of order s′ (j+1)⁴ + εP, so the
  admissible slack is governed by P and not by N. (Sketch.) If the
  restart can be run with the potential P/(B + s′) for a fixed offset
  B, the hypothesis s ≤ cN relaxes to s ≤ cP/(j+1)⁴ whenever growth
  runs for enough rounds. Splitting the slack into labels inside and
  outside the final blocks, the inside part is at most √(P g_in).
  Failure of the relaxed hypothesis on the inside part would force
  g ≥ c² P/(j+1)⁸, which is again linear in the entropy since P ≥ N/2.
* **Parities.** Uncertain bits with zero first-order correlation to
  every listed centre. Their Gaussian vector is zero. They never enter
  a ball, yet each can carry covariance θ with its own membership.
  With m of them the slack is mθ ≈ N while g ≈ mθ².

So the remaining question, in its sharpest form:

> Can a prior and a matroid have, at Ω(L) levels, lower-half masks
> whose entropy T = mθ is carried redundantly by Θ(m) bits with no
> first-order correlation to any Θ(T) of them, each having covariance
> about θ with its own membership?

If no, the exponent drops to α = 1 up to logarithms and the transfer
theorem gives O(n polyloglog n). If yes, the example is the thing to
study. Section 5 records why the obvious candidates fail.

## 4. The entropy bill is a slack bill

(Derived.) At a node write cᵢ and pᵢ for the mask and winner marginals
given the history, and Δpᵢ for the change in pᵢ on learning the split.
Since rank(A) = |A ∩ G| for a prefix,

    s = E rank(A) − c·p = ∑ᵢ Cov(Aᵢ, Gᵢ) = ∑ᵢ E[(Aᵢ − cᵢ) Δpᵢ].

Individual covariances may be negative. The sum is not, by comparing
with an independent copy of G.

The lemma fails at a node only if s > c₁N, and N is of order mθ there.
So the split entropy of all failing nodes is O(∑ s). Summing the
identity over all nodes and using Cauchy–Schwarz over levels and labels,

    ∑ s ≤ √(∑ Var(Aᵢ)) √(∑ E Δpᵢ²) ≤ √(nL/4) √(n/4) = n√L/4.

This recovers the square root without mentioning g node by node, and
says what must be bounded to do better: the total own-bit covariance
along the tree. Equality needs Δpᵢ proportional to Aᵢ − cᵢ at every
level, a random walk of the win probability driven by the label's own
position bits.

**Exchangeable priors pay O(n).** (Derived.) Let the order of the
units, single labels or fixed packets, be uniform. With f(x) the
expected rank of a random x-fraction, f is concave and the slack of a
node on the quantile interval [a,b] is f((a+b)/2) − (f(a)+f(b))/2.
At depth j there are 2^j intervals and their defects sum to at most
2^(−j) (f′(0) − f′(1))/8 ≤ 2^(−j) n/8. Hence ∑ s ≤ n/4 over the whole
tree. The same follows per unit from monotonicity. The expected winner
count of a unit is nonincreasing in its position. If D is its range
over the current node then the own-bit effect is at most D, and
E D(child) ≤ D − effect/2 because the count as last unit of the lower
half dominates the count as first unit of the upper half under the
obvious coupling.

So a tight prior cannot be exchangeable at any fixed granularity. It
must correlate what happens inside a unit with the position of that
unit at every scale.

## 5. Things that do not work

* **Random level assignment.** (Dead.) Letting each label be predicted
  at one random level loses the factor d again. Shearer gives
  E H(A_S) ≥ H(A)/d for a random 1/d-sample and nothing better.
* **∑ over levels of the own-bit covariance is O(1) per label.**
  (Dead as a per-label statement.) Take a parallel pair whose two
  labels share a position path for L levels, with internal order equal
  to the majority of the path bits. Each label has own-bit covariance
  about ±1/√L at every level. The two signs cancel, so s = 0 at every
  node and the lemma applies. The statement that survives is about
  ∑ s, not about single labels. I do not know whether ∑ s = O(n)
  holds for all priors once blocks are compared at P.
* **Uniform packets as the tight example.** (Dead.) Packets of size
  √L in uniform packet order have θ = 1/√L at every level and total
  order entropy n√L, which looks tight. But the threshold element of
  a label in another packet separates from it at depth j with
  probability 2^(−j), so g/m ≲ 2^(−j). Only the top log₂ L levels can
  be informative. Below that the lemma predicts by sorting packets.
* **Sparse splitting pairs.** (Dead.) Parallel pairs that stay
  together except for a θ′-fraction per level have s = Θ(λN), a
  constant-factor failure of the slack hypothesis. They also have
  g ≈ mθ′, linear in the entropy, so they pay for themselves.
* **Learning a low-entropy bisection in sublinear comparisons.**
  (Probably dead as first stated.) Blocks of size t each hiding one
  swapped pair across the median cost t/log t comparisons per bit to
  resolve, and 2/log t errors per bit to ignore. The path lemma makes
  this unnecessary.

## 6. What the slack counts, and what a tight prior must look like

This continues section 4. The target is the total slack ∑ s over the
tree, since the split entropy of all failing nodes is O(∑ s).

**Deficiency identity.** (Derived.) At a node condition on the history
and let σ′ be an independent order from the same conditional law, with
lower half A′. Write G(σ|A′) for the greedy basis of A′ in the node
minor under the true order σ. Then

    s = E [rank(A′) − |G ∩ A′|] = E |G(σ|A′) ∖ G|.

The first equality is the exchangeability of σ and σ′. The second
holds because G ∩ A′ is contained in G(σ|A′). So the slack counts the
labels of a resampled lower half that lose in the node but would win
if the other resampled half were deleted.

**Separation happens once.** (Derived for a fixed partner, sketch in
general.) For fixed order of the others, a label i wins iff it
precedes its threshold element κ(i), the last element of the earliest
prefix of the others that spans i. Given the buckets at depth j, the
bucket of κ(i) is structural. Label i is undecided exactly while that
bucket is its own. When κ(i) is a fixed partner, as for parallel
pairs with a symmetric conditional law, the own-bit covariance at a
node equals a quarter of the conditional probability that the two
separate there. It sums to at most 1/4 per label over the whole tree.

**Bias cancels inside a block.** (Sketch.) While i and κ(i) are
undecided they have the same position bits. If i ends below κ(i)
then κ(i) loses. A prior that makes i more likely to end below κ(i)
when their common path is low raises the covariance of i and lowers
that of κ(i) by the same amount. The majority pair of section 5 is
the extreme case. So drift of win probabilities along shared bits
does not create slack. Slack needs the winner **count** of a half to
respond to the split.

**The tight shape is a density walk.** (Derived as a consistency
check, not as an existence proof.) When the mask law is symmetric
under complement, s = E λ(A)/2 for the connectivity λ of the cut in
the node minor. A node with slack θm passes winner density ρ + 2θ to
its lower half and ρ − 2θ to its upper half. With θ ≈ 1/√L the
density performs a walk of step 2θ and saturates after about L levels,
using exactly the available variance. Nothing in the rank budget
forbids this. Hence a counterexample to ∑ s = O(n) must be

> a matroid and a prior in which, for Ω(L) levels, each node is nearly
> a direct sum of its two halves with coupling λ ≈ m/√L, for
> 2^(m/√L) different balanced cuts of that node.

Two families that cannot do it. (Derived.)

* Exchangeable orders of fixed units. Coupling inside a node of
  relative size 2^(−j) decays like 2^(−j), as in section 4.
* Generic subspaces, one of dimension q per packet, in a common space.
  Coupling at a node is the rank deficit. The lower child is then free
  and only the all-upper path stays nontrivial, as for uniform
  matroids. The total slack is O(n).

A fixed structural hierarchy with one fair flip per node does have the
right couplings but only n bits of order entropy, so it is solved by
sorting. The open case needs many admissible cuts per node **and**
couplings that survive contraction of everything earlier. I do not
know whether that is possible. A proof that it is not would give
∑ s = O(n) and, through the transfer theorem, O(n log log n).

## 7. What I would do next

1. Check section 3 against the actual constants in RANDOM_EPOCH and
   GROWING_BALLS. If it holds, state the local hypothesis with the
   redundancy profile and rerun the Hölder step.
2. Try the relaxed slack hypothesis s ≤ cP/(j+1)⁴ for growing blocks
   with the inside/outside split. This would dispose of packets.
3. Decide the two boxed questions. They are the same obstruction seen
   from the mask (section 3) and from the matroid (section 6). The
   cleanest target is ∑ s = O(n) over the split tree for every prior.
   A first test is a search over small binary matroids for a node
   with many balanced cuts of small positive connectivity whose two
   child minors again have such cuts.

## Verification scope

[Lean](LinearMatroid/SqrtBarrier.lean) checks the scalar steps only: the
pivot gap in both cases and its median bound (section 2), the
arithmetic and geometric mean step for the stall and the summed
harvest inequality (section 1), the density shift (section 6), and
the entropy against variance arithmetic of
[DEVIATION_MASS.md](DEVIATION_MASS.md). Rational arithmetic, no axioms
beyond the core ones. The whole library, with this module registered,
built without errors after merging main at f175e9a (791 jobs). The slack
identities, the exchangeable bound and everything marked sketch are
written arguments.
