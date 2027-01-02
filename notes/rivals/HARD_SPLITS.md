# What a cheap split must preserve on the hardest inputs

[Exact feedback](../prediction/FEEDBACK.md) gives a quantitative test for lossy lists with all earlier answers available.

[Critical density](../prediction/CRITICAL_DENSITY.md) gives a uniformly dense
hard sequence if linear optimisation fails. Even an auxiliary problem
whose winners almost all lift cannot gain a linear rank excess.

[Probe replay](../entropy/PROBE_REPLAY.md) forces a separation between fixed
and sequential tests against a certified chain on these priors.

**Update.** [Hidden subsequences](../lower-bounds/HIDDEN_CHAIN.md) allow advice to
order just the winners, or just the errors of a reference prediction.

Suppose the universal expected linear comparison conjecture fails.
Then there are matroids and distributions on their strict orders,
of sizes n tending to infinity, with the following property.

Make O(n) expected comparisons. Call the transcript T, including
the random coins. Using T, partition the labels and put **any**
matroid on each block. Let Y be the union of their minimum bases,
using the original weights. The blocks can depend on the comparisons.
The only approximation requirement is

    E |Y △ G| = o(n),

where G is the actual optimum. We do not charge the preparation for
finding Y. It need only specify the problems. The conclusion below
also applies if the local solvers are still unknown.

Write pᵢ = Pr[i ∈ G], ρ = rank/n and h = H(G)/n in bits. On the
same sequence of hard distributions, for **every** such preparation,

* Learning T discloses o(n) bits about G and moves the membership
  probabilities by o(n) in expected sum of squared changes.
* For every union A of blocks chosen from T, the local ranks on A
  sum to ρ|A| up to expected absolute error o(n). For every fixed
  continuous function ψ on [0,1],

      E |∑_{i ∈ A} ψ(pᵢ) − (|A|/n) ∑ᵢ ψ(pᵢ)| = o(n).

  This controls the distribution of the initial membership probabilities
  across blocks. It allows atoms and does not assert all pᵢ are equal.
* The entropy of the true answer on A, conditional on the particular
  transcript t, satisfies

      E_t |H(G ∩ A | T=t) − h · size(A)| = o(n).

  For any two disjoint such unions A,B,

      I(G ∩ A ; G ∩ B | T) = o(n).

  Conditioning matters. The names of two random sets may themselves
  share many bits through the preparation.
* A uniformly random label lies with high probability in a growing
  block whose conditional optimisation cost per unit of the potential
  below is within a factor 1−o(1) of the record. This holds even when
  earlier block answers are supplied in an order chosen from T.

The first three conclusions hold uniformly over unions. For instance
one can choose the maximiser of the absolute entropy discrepancy for
each transcript, by free search using the prior. All limits concern
prior averages. Sublinear information need not imply small total
variation or exact independence.

## Why this helps

A positive approach can now look for a split with **unequal** local
statistics, even if every resulting problem looks difficult on its
own. It suffices to contradict any one of these properties for every
candidate sequence. In particular the argument pays for an arbitrary
number of disjoint, individually hard subproblems of total size n.
The [earlier record-rate test](../prediction/RECORD_RATE.md) charges for oracle
calls of total size o(n) when looking for linear gain.

Two examples of splits available on the hard sequence are useful.

1. Partition by weight quantiles into any fixed number of intervals.
   This takes linear comparisons by selection. Contract all preceding
   intervals in each problem. Greedy is exact. Thus every macroscopic
   interval must have the same limiting rank density (along a convergent
   subsequence), answer entropy per label and distribution of pᵢ.
   For rank counts this even gives

       E max_j |r(first j labels) − ρj| = o(n).

   Indeed take a fixed fine grid and use unit rank increments between
   its points, then let the mesh tend to zero.
2. Choose an arbitrary fixed set A with r(A) − ∑_{i ∈ A} pᵢ = o(n).
   Solve the restriction and contraction. Moving A first changes
   precisely r(A) − |A ∩ G| winners, so this also qualifies. In
   particular every such nearly tight set satisfies
   r(A) = ρ|A| + o(n). More generally the same proof works for any
   T-chosen set with o(n) expected slack. It also applies to an
   [improving cut](../exchanges/IMPROVING_CUTS.md) with o(n) expected crossing
   matching size.

## Choosing a single hard sequence

For a matroid and prior let D be the minimum expected cost of a
deterministic comparison tree correct on **every** order. Prune
repeated comparisons. There are finitely many trees at any fixed
size, so D is continuous in the prior. Use the following statistics
x of the answer law, each in [0,1].

* The rank density ρ, the entropy density h, and
  V/n = (∑ pᵢ(1−pᵢ))/n, each with coefficient one.
* For an enumeration t₁,t₂,... of the rationals in [0,1], the
  statistics (∑ min(pᵢ,tⱼ))/n with coefficients 2^(−j).

Put g(x) = 3x − x² and define

    W = n (1 + ∑_x coefficient(x) g(x)).

Here the sum indexes the named statistics, including repeats.
We have n ≤ W ≤ 9n. The series converges uniformly. For each size
ceiling N maximise D/W over all nonempty matroids of size at most N
and all priors. Write R for the maximum. It is attained by compactness.
Finite minimax gives an always correct randomised solver of expected
cost at most 9Rm on every fixed order of any m-label matroid up to
the ceiling. One can also use a rational mixture arbitrarily close
to this bound, adding at most m. Structural computation is free.

If the conjecture fails, R tends to infinity, hence so does the
size n of the maximising instance. We work on these maximisers.
No effectiveness of a real-valued prior is needed to take a lower
bound on a finite comparison game.

## Paying for approximate splits

For a prediction with expected k mistakes in membership bits,
use one level of [shared sample repair](../repair/SQUARE_REPAIR.md) at rate p.
The four live problems have total expected size at most

    2pn + 2k/p.

Invoke the ceiling solver on them. In particular if k = o(n) take
p tending to zero with k ≤ p²n. This gives expected cost o(Rn),
including the O(n) filters. The argument uses the same ceiling,
even if a child equals its parent. There is no recursive assumption
about smaller sizes.

This also shows V = Ω(n) on the chosen sequence. Otherwise, on
a subsequence, predicting the more likely bit at each label would
give k ≤ 2V = o(n), contradicting D = RW ≥ Rn. In particular the
rank and corank are both linear, since V is at most either one.

## The potential calculation

Solve the blocks in any T-chosen order. At step j use an optimal
distributional tree for the conditional prior given T and the
earlier local answers. Ignore any additional earlier comparisons.
Use an arbitrary exact tree on histories of probability zero. Write
mⱼ for the size, xⱼ for the corresponding conditional statistic and
Dⱼ,Wⱼ for the conditional cost and potential. They are random
variables measured just before solving the block. Skip empty blocks.

The assembled strategy, including final repair, is always correct.
Its expected cost bounds D from above since randomisation averages
deterministic trees. Thus

    W ≤ o(n) + E ∑ⱼ Dⱼ/R ≤ o(n) + E ∑ⱼ Wⱼ.                  (1)

For each statistic let Δ = E ∑ⱼ mⱼ xⱼ − nx. Each Δ has an upper
bound e = o(n) with e nonnegative.

* Rank totals differ by at most k in expectation.
* For entropy the chain rule gives H(Y | T). The error indicator
  vector has entropy at most n H₂(k/n) = o(n) by subadditivity
  and concavity of binary entropy. This bounds the change from G
  to Y even conditionally on average. Take e = n H₂(k/n).
* For the remaining statistics use concavity of the scalar function
  of each marginal and conditioning. For each label its block is
  known at T. The pre-solve marginal qᵢ for its bit of Y has mean
  Pr[i ∈ Y]. Each scalar function is 1-Lipschitz, so e = k works
  uniformly. For variance specifically,

      Δ = ∑ᵢ (Var(Yᵢ) − Var(Gᵢ)) − ∑ᵢ E (qᵢ − Pr[i ∈ Y])².

The exact tangent identity yields, for every statistic,

    E ∑ⱼ mⱼ g(xⱼ) + E ∑ⱼ mⱼ (xⱼ−x)²
        = n g(x) + (3−2x)Δ.

Since 1 ≤ 3−2x ≤ 3, the last term is at most 3e − (e−Δ).
Combine this with (1). The expected sum of Wⱼ − Dⱼ/R, every fixed
statistic's weighted squared dispersion, and every fixed e−Δ are
all o(n). Indeed these nonnegative quantities, with the stated
positive coefficients, sum to at most o(n) plus three times the
weighted errors. Those errors sum to o(n).

The cost conclusion follows by weighting blocks by mⱼ/n, using Wⱼ
at least mⱼ. Bounded sizes cannot approach the diverging record,
by sorting. For variance the identity gives ∑ E(qᵢ−pᵢ)² = o(n)
by the triangle inequality in mean square and the Hamming bound.
Conditional expectation at T gives the same conclusion for the
true answer's posterior marginals. The entropy loss gives
I(G;T) = o(n).

## Passing to unions

Cauchy–Schwarz turns each squared dispersion bound into
E ∑ⱼ mⱼ |xⱼ−x| = o(n). For the marginal statistics, replacing qᵢ
by pᵢ costs o(n) in expected total absolute error. The functions
1, p and min(p,t) at rational knots span continuous piecewise linear
functions with those knots. Uniform approximation proves the result
for every fixed continuous ψ.

For entropy, put the chosen union first and apply the conditional
chain rule inside it. The mean absolute discrepancy given T is
bounded by the preceding sum of absolute deviations. Replacing Y
by G costs at most the mean conditional error-vector entropy.
Repeat for A, B and their union, always using the same preparation.
The three size terms cancel in conditional mutual information.

## A test using only the prior and pivot probabilities

Take a uniformly random label I, independent of the input. Choose any
fixed number d of rules for selecting prefixes. A rule can take a
prescribed fraction of the cheapest labels or stop just before a
prescribed pivot. The pivot identities may depend on n and on the
prior. More generally the rule may use O(n) expected comparisons to
select a prefix. Define

    zⱼ(i) = Pr[rule j includes i].

For every fixed continuous ψ and continuous F on the d-dimensional
unit cube, the hard sequence satisfies

    Cov_I(ψ(p_I), F(z₁(I),…,z_d(I))) = o(1).

These probabilities are all available from the prior alone. For
example the usual relative position of label i (its expected
fraction of predecessors) is one minus its inclusion probability
for the prefix through a uniformly random pivot. Selection of that
prefix costs a scan. The statement also tests the entire distribution
of a label's relative position at any fixed list of quantiles.
It does not give independence from a growing list of pivots.

**Proof.** For each rule applied to the actual order, its prefix P
satisfies r(P) = |G ∩ P|. Given the rule's transcript, P is known,
so its expected slack relative to p is o(n) by posterior squared
movement and Cauchy–Schwarz. Equivalently, sample a *separate*
order from the prior and use the resulting P as a mask for the
actual problem. Its expected slack relative to G is o(n).

Take any fixed monomial in the zⱼ. Draw a fresh independent mask
for each factor, including repeated factors. Their intersection A
still has expected slack o(n), by nonnegativity and submodularity
of rank minus the actual winner count. The corresponding two-block
split therefore satisfies the histogram conclusion. For a fixed i
the probability of membership in A is precisely the monomial at i.
Averaging the histogram estimate over the draws proves the covariance
bound for this monomial. Linear combinations and uniform polynomial
approximation on the cube finish the proof. All draws can be combined
into a finite distribution on masks. Randomised preparation here
only needs existence on a finite comparison game.

## Formal scope

[HardSplits.lean](../../LinearMatroid/HardSplits.lean) verifies the rational
tangent and weighted dispersion identities, the conditioning charge,
the small-repair and record inequalities and the final information
subtraction, intersection slack and finite averaging over masks.
[SquareRepair.lean](../../LinearMatroid/SquareRepair.lean)
covers the error accounting used by the repair. The extremal-prior
construction, Shannon entropy arguments, probability interpretation,
approximation and asymptotic conclusions are mathematical proofs.
