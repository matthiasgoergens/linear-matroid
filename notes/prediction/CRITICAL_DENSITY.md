# A critical rank fraction for partial prediction

[Critical layers](../cuts/CRITICAL_LAYERS.md) force almost all labels into repeated hard summands of nearly uniform density if linearity fails.

[Improving paths](../rivals/IMPROVING_PATHS.md) force long increasing
paths through changing reference bases on every critical sequence.

[Replaying experiments](../sampling/MASK_REPLAY.md) removes the restriction on
seeing the sample. At the sampling endpoint it yields fixed two-base
instances resisting every linear-cost membership predictor with
positive constant advantage.

[Paying for exact calls](PAID_DENSITY.md) lowers the critical rank
fraction bound to 3/4 plus any fixed positive constant. At the
endpoint a random dual restriction has nearly fair winner marginals.

Suppose the general expected linear comparison conjecture fails.
Then there is **one number θ in [1/2,23/24]** and a sequence of
matroids with priors on strict orders, n tending to infinity, having
all the following properties. Write G for the minimum basis,
pᵢ = Pr[i ∈ G], and ρ = rank/n.

1. **Uniform density.** ρ = ceil(θn)/n and r(S) ≥ ρ|S| for every
   subset. In particular these matroids can be partitioned into two
   independent sets. Their duals are uniformly dense as well.
2. **No cheap information.** Every experiment with expected O(n)
   comparisons learns o(n) bits about G and moves the marginals
   by o(n) in expected total absolute change. Moreover
   Σᵢ (pᵢ−23/24)₊ = o(n).
3. **No denser auxiliary problem.** Use such an experiment to choose
   any U and any matroid on U of rank w. If its optimum F satisfies
   E|F outside G| = o(n), then

       E (w − ρ|U|)₊ = o(n).                                 (1)

   The experiment need only specify the matroid. It never has to
   compute F. It may use the prior, randomness and all previous
   comparisons. No answer on the other labels is required.

This last property is one-sided, in contrast to the construction in
[hard splits](../rivals/HARD_SPLITS.md) which needs an approximate answer on
all labels to compare local densities. We do not assert the two hard
sequences are the same. A cheap prefix is a special case of (1).
Even a completely different auxiliary matroid with almost all its
winners correct cannot increase the density on a linear set.

If θ = 1/2 we can require even sizes, by the doubling argument
below. At θ = 1/2 the even uniformly dense instances of rank n/2
are exactly matroids partitionable into two bases. We have not
established that θ must be 1/2.

## Consequences for the search

* Every cheap prefix P fills its rank. Hence
  E maxₚ (r(P)−ρ|P|) = o(n) over **all** prefixes. Indeed test a
  fixed fine grid of quantiles by linear selection and take the
  largest excess. Between grid points the change is bounded by
  the mesh in labels. Then let the mesh fraction tend to zero.
  This strengthens the [flat prefix](../pivots/FLAT_PREFIX.md) promise on
  this hard sequence by tying it to uniform density and a prior.
* Every set S with r(S)−p(S) = o(n) has
  r(S) = ρ|S| + o(n). Use the restriction to S, whose expected
  number of extra winners is exactly the slack. The same holds in
  expectation for transcript-dependent choices using posterior
  marginals. For **any** selected collection of disjoint auxiliary
  problems with o(n) total expected extra winners, the sum of their
  positive density excesses is o(n). Take the direct sum of just
  those above density ρ.
* No linear set B has p(B) = o(n). Indeed restricting to its
  complement U loses at most p(B) winners in expectation, and
  w ≥ ρn−p(B). Thus ρ|B| ≤ w−ρ|U|+p(B). This excludes an atom
  at zero in any weak limit of the marginal histograms.
* No individual comparison or adaptive experiment can have even
  a constant expected information gain **per comparison** on
  these priors, by the stronger bound in the construction below.
  In particular the priors have genuinely uncertain answers.
  From the upper tail and Σpᵢ = ρn one gets
  Σpᵢ(1−pᵢ) ≥ ρn/24 − o(n).

One route to a positive result is therefore to increase the rank
fraction of some almost correct auxiliary problem on uniformly dense
instances. For each proposed limiting θ it suffices to do this by
some fixed positive fraction of n with arbitrarily small expected
error fraction, at comparison cost linear for each accuracy.
The fraction may depend on θ but must stay positive as the error
fraction tends to zero. Indeed choose first a fixed higher threshold
below the claimed gain and then the error tolerance using the
quantitative inequality below. This avoids requiring uniform cost
constants as θ varies.

## What counts as easy?

Say t is easy if, on every nonempty matroid with r(S) ≥ t|S| for all
S, we can predict a subset W with

    E score(W) = E[|W| − 24 |W outside G|] ≥ c n

for some fixed c > 0 in expected O(n) comparisons on every order.
No independence is required. The constants can depend on t.

**If 1/2 is easy, exact optimisation is linear.** Apply the
[density cut](../projections/PARTIAL_STEP.md#choosing-a-direction-without-comparisons)
on the current m labels. In one orientation it supplies a contraction
on u labels with rank q ≥ m/4 and every subset of rank at least half
its size. Every winner lifts in that orientation. Apply the predictor,
then intersect its output with a fresh uniform q-subset of the u
labels. By linearity the expected score after thinning is at least
cq ≥ cm/4. This keeps the size at most the current oriented rank even
when W is dependent. Nothing needs padding.

Force the guesses, contract them, and truncate to the oriented rank
minus their number. Recurse to predict the remainder. By the
[residual lemma](../sampling/NOISY_CORE.md#recursing-to-predict), errors add
and complementation preserves the number of misses. The expected
sum of active sizes is at most 4n/c since expected progress dominates
score. Total guesses along the path number at most n, irrespective of
orientation changes. Summing the conditional score inequalities gives
at most n/24 expected misses. These assertions follow first up to any
fixed depth and then by nonnegativity of size and mistake counts.
[Fresh square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
at rates 2/7 now shrinks expected size by a factor at most 83/84.

Easy thresholds form an upper interval. Every t > 23/24 is easy by
guessing all labels. They are also open to the left within [1/2,1].
Indeed raise the floor from t−η to t by elongating by k = ceil(ηn).
The new rank of S is min(|S|,r(S)+k). This is a matroid since its
independent sets are sets of nullity at most k. For augmentation,
if the smaller set already has nullity k the larger independent set
has higher original rank and supplies a rank-increasing element.
Otherwise any new element works. Every original greedy winner still
wins by the rank formula. At most k extra winners occur, so a score
of cn loses at most 24k. Choose η sufficiently small and sort the
bounded small cases.

Under failure let θ be the infimum of the easy thresholds. Thus θ
is hard, and every fixed b > θ up to one is easy. This is the point
of considering a continuum of rank floors.

## Exact uniform density at the critical value

Hardness at θ persists if we require ρ = ceil(θn)/n and uniform
density. For a general instance at floor θ, elongate by one and
truncate at ceil(θn). Every subset now has rank at least ρ times
its size, since (ρ−θ)|S| ≤ 1. Truncation keeps an initial segment
of the elongated greedy answer. Thus at most one of the resulting
winners is wrong for the original problem. A linear positive score
on this family would lift at a loss of at most 24 and solve the
floor problem, sorting bounded cases.

For θ = 1/2 the alternative doubling argument above needs no
elongation. Take two copies of the floor instance with identical orders and
a fixed order between copies. The direct sum has floor 1/2, and
truncation to rank n
retains the floor. Every retained winner is correct in its copy.
Choose one copy uniformly to transfer the predictions back at half
the total expected score. Thus this even-size family would suffice
as well. The two-base equivalence uses matroid partition. For dual
density apply r*(S) = |S|−r(E)+r(E outside S).

## A single prior resisting every cheap experiment

For each integer j ≥ 2 take a uniformly dense critical instance
on which no randomised tree guarantees expected

    score(W) − comparisons/j³ ≥ n/j

on every order. Otherwise for that j the score and cost bounds
would both follow since score ≤ n. By finite minimax there is a
prior against which every tree has expected penalised score at most
n/j. Use trees with no repeated queries on any path. They suffice
since repetitions can be simulated. Exhaustive unweighted search
and rational mixtures suffice. Sizes tend to infinity since sorting
defeats this bound on bounded sizes.

We still need a prior on which the experiment itself reveals little.
For a posterior law P write

    L(P) = H(G) + Σ pᵢ(1−pᵢ)

in bits and variance units. Under the prior just chosen, maximise

    L(prior) − E L(posterior) − E comparisons/j

over finite experiments. An optimum costs at most 2jn since doing
nothing is available. At **every positive-probability leaf** no further
experiment can decrease L in expectation by more than its expected
cost divided by j, by splicing it in. Previously answered queries can
be simulated there. The two components of the decrease are mutual
information and expected squared marginal movement, both nonnegative.

At each leaf take the best conditional expected score penalised by
future comparisons/j³, allowing abstention. The average of these
nonnegative values is at most n/j + 2n/j² by the original game.
Choose a leaf attaining at most that average. Its conditional law
is our new prior. All expected O(n) experiments have expected score
at most o(n), and both information gains are o(n), with total
absolute movement o(n) by Cauchy–Schwarz. Guessing just the labels
above probability 23/24 proves the tail claim.

## Why even an unsolved auxiliary problem cannot gain density

Fix b > θ with b ≤ 1. Take its easy predictor with guarantee s times
input size. In the proposed auxiliary matroid N on U, choose C
maximising b|C|−r_N(C) using no comparisons. On the remaining u labels
the contraction has rank floor b, by comparing with C ∪ X for every X.
Comparison with the empty set gives r_N(C) ≤ b|C|. Consequently

    u ≥ (w − b|U|)₊.

Every winner of the contraction belongs to F by decreasing rank
increments. Apply the easy predictor to this contraction, skipping an
empty ground set. Every additional wrong guess on lifting lies in
F outside G. On the selected priors, writing e = |F outside G|,

    s E (w − b|U|)₊ ≤ 24 E e + n/j + 2n/j² + E total cost/j³.

The total includes preparation and one predictor call, hence is O(n)
for fixed b and preparation. This inequality also allows the choice of
preparation to vary with j. If E e = o(n), divide by n, pass to the
limit for fixed b and only then send b down to θ. Since ρ ≥ θ this
proves (1). No uniform lower bound on s as b decreases is used.

## Scope of verification

[Lean](../../LinearMatroid/CriticalDensity.lean) checks truncation and
winner lifting, rank floor arithmetic, contraction size, score transfer,
and scalar inequalities for the repair and prior arguments. The
elongation construction, minimax, conditioning and limiting arguments
are written proofs. The result does not yet rule out a critical density.
