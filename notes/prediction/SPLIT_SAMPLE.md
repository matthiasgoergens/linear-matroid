# One sorted sample tests many proposed splits

[Private copies of shared coins](PRIVATE_COINS.md) remove the disjointness requirement below and give a sharp binomial tail.

We want to learn where to compare without knowing a layout in
advance. Here the data are a menu of subsets X of the labels.
A proposal says to do greedy on X, then on its complement after
contracting X. No proposal asserts that all of X is cheaper.
In fact their prices can interleave arbitrarily.

Write G for the true minimum basis in strict order. The loss of X is

    d(X) = r(X) − |G ∩ X|.

The two local solves give a basis missing exactly d(X) winners.
Indeed the restriction keeps all global winners inside X, and every
winner after contraction is a global winner by diminishing returns.
The number selected from X is r(X).

## Algorithm and bound

Let n ≥ 2 and let L ≥ 1 be the number of proposals, fixed before
drawing the sample. Suppose for each X the components of both M|X
and M/X have size at most b. Components, including any singleton
loops, can be computed without prices. They can differ completely
between proposals.

Sample each label with probability p independently and sort the sample
S once. For **every** X, contract X − S and delete everything outside
X ∪ S. In this minor measure the deficit of X ∩ S using the sorted
order on S. Call it z(X). Choose a proposal minimising z and run just
its two local solves. For fixed input prices the expected number of
missed winners satisfies

    E d(chosen) ≤ O(b² p^(−2b) (min_X d(X) + ln(2L))).           (1)

The comparisons cost O(n p log(2n) + n log(2b)) in expectation.
The score calculation can be exponential in n and costs no further
price comparisons. The procedure does not need the minimum loss.
Any prior comparison preparation can be conditioned on, with its
cost added separately.

For fixed b, set l = ceil(log₂(2n)) and p = 1/l. Write
D = (1+log₂(1+log₂ n))(1+log₂(1+log₂(1+log₂ n))).
By [one-shot repair](../repair/REPAIR_FRONTIER.md), exact Las Vegas
optimisation takes expected linear comparisons whenever

    min_X d(X) + ln(2L) = O(n / (l^(2b) D)).

This includes a menu of exp(Ω(n/(l^(2b) D))) splits with one
exactly tight choice. A proposal can encode exponentially many
bases. For example a restriction consisting of many parallel pairs
admits every choice of one label per pair. We never enumerate their
price assignments.

## Why partial observation is sufficient

For each X put Y = E − X. Let A and B be the local answers on M|X
and M/X respectively. Two sets of disagreements have size d(X).

* Left losses are the members of A outside G.
* Right gains are the members of G in Y outside B.

This identity holds in every minor. First delete unsampled Y. The
left losses can only shrink, since A stays fixed and deleting labels
preserves wins. Next contract unsampled X. The right gains can only
shrink, since the fully contracted answer on the retained Y stays
fixed and contracting labels preserves losses. Thus on every sample

    0 ≤ z(X) ≤ d(X).                                           (2)

We can lower-bound the score by switching which count we track at
each step. Let q = p^b.

1. Initially at least d(X)/b different components of M/X contain
   a right gain. Mark one such label in each. Whenever a marked
   component is entirely sampled, its mark remains a winner after
   deletion, but stays out of the fully contracted answer. The
   latter follows because deletion in other components of M/X
   cannot affect that component. The events are independent and
   have probability at least q. Except with probability at most
   exp(−q d(X)/(8b)), at least q d(X)/(2b) gains persist by the
   lower binomial tail.
2. Now **switch to counting left losses**. Their number d' equals
   the surviving right gain count. Conditional on the sample in Y,
   mark one left loss in each affected component of M|X. There
   are at least d'/b marks, fixed before inspecting S ∩ X. Each
   entirely sampled component keeps its mark in the local restriction
   answer, since contracting elsewhere in M|X changes nothing there.
   The mark still loses globally after the additional contractions.
   Except with probability exp(−q d'/(8b)), at least q d'/(2b)
   marks survive.

Consequently

    Pr[z(X) < q² d(X)/(4b²)] ≤ 2 exp(−q² d(X)/(16b²)).

For u ≥ 0, except with probability exp(−u), every proposal with
d(X) above 16 b² (ln(2L)+u)/q² has score at least q² d(X)/(4b²).
The chosen score is at most the best true loss by (2). Integrating
this tail proves (1). Independence between proposals is unnecessary.

## A version with large components

The proof uses only certificates in the two local matroids. For a
right gain y use its fundamental circuit at B in M/X. If fully sampled,
its cheaper members still span y there. For a left loss x use its
fundamental cocircuit at A in M|X. If fully sampled then all contracted
labels are in the complementary hyperplane. The cheaper labels in X
are there too, so x remains a local winner.

Thus (1) still holds if at each step with m current disagreements one
can choose at least m/b marks with disjoint certificates of size at
most b on that side. For the left step this must hold after the
first deletion, before seeing any left sample coins. These witnesses
can be hidden. With large components the cost of the final two local
solves must be supplied separately.

## A limit of deciding exactly between two proposals

Two individual bases can be distinguished by [one symmetric exchange](RARE_SCALE.md).
Allow one side of that duel to be a family of independent pair
choices and even **two alternatives** can require Ω(n) comparisons.

Over the binary field take coordinate labels e₀,…,eₘ and let
u be their sum. Add u and vᵢ = u + eᵢ for 1 ≤ i ≤ m. The first
alternative is the coordinate basis. The second is the face obtained
by ordering the singleton u first, the m pairs {eᵢ,vᵢ} next, and
e₀ last, filling each block boundary. Modulo u each pair consists of
parallel copies, independent across pairs, so this face consists
exactly of u and one choice per pair. The alternatives are disjoint.
The second face uses **three layers** with component sizes at most
two. M/u alone still has e₀, whose image is the sum of the pair
directions. Hence we cannot drop the last layer and count this as
a two-layer lower bound.

On the baseline order put e₁,…,eₘ, then e₀, then u, then v₁,…,vₘ.
For alternative i move vᵢ to the front and eᵢ to the end. Greedy takes
vᵢ and all positive-index coordinates except eᵢ. They span e₀,
then u adds the missing direction, completing the second answer.
Every comparison avoiding the two moved labels is unchanged.
For error probability at most 1/3 on each input, couple the coins on
baseline and alternative i. The baseline computation must touch pair
i with probability at least 1/3. One comparison touches at most two
pairs, so the expected baseline cost is at least m/6.

The obstruction concerns exact identification. The changed bases
are just two exchanges from the baseline. It does not rule out
finding a useful approximate split, nor does it require superlinear
comparisons. The existence of sufficiently small menus with cheap
local solves for arbitrary matroids remains open.

## Checks

[Lean](../../LinearMatroid/SplitSample.lean) proves equality of the
two loss counts, their persistence implications and the one-sided
score bound from greedy rank tests. The component and circuit arguments,
concentration, repair consequence and lower bound are written proofs.
The [checker](../../scripts/check_split_sample.py) enumerates splits and
samples on seeded binary and Vámos orders and checks the changed
answers of the duel.
