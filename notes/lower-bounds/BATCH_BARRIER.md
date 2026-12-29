# Why a bounded number of comparison rounds cannot suffice

[Lattice blocks](LATTICE_ROUNDS.md) strengthen the pair-comparison lower bound to polynomial overhead for fixed rounds and Ω(log log n) rounds at linear work.

[A cube mixture](CUBE_ENTROPY.md) defeats every fixed graph with
linear orientation entropy even conditional on the answer, while
adaptive optimisation costs linear comparisons on average.

**Update.** [Hiding subcubes behind guards](../adaptive-tests/GUARDED_CUBES.md) extends
the round bounds to arbitrary set minima and maxima, even for
exposing short actual certificates.

The [bounded-degree preparation conjecture](../exchanges/SWAP_COMPONENTS.md#bounded-degree-preparation-conjecture)
asks for a constant fraction of labels with bounded degree in the
possible-exchange graph. Here we show that **linear work requires
unbounded adaptivity**, even on binary matroids given as two disjoint
bases. The obstruction also applies to exact optimisation.

A round is a batch of arbitrary weight comparisons chosen using private
randomness and all answers from preceding rounds. Unweighted computation
is free. Degrees are computed from the comparison transcript alone.
An edge needs a witness in some order consistent with that transcript,
even if the order has probability zero under the distribution used to
prove the lower bound. We require correctness on every strict order.

**Theorem.** Fix a degree bound k and a fraction δ > 0. For every fixed
number R ≥ 1 of rounds, getting at least δn vertices of degree at most
k in expectation on every input requires

    Ω(n log⁽ᴿ⁾ n)

worst-input expected comparisons on a family with n = 2^(d+1). Here
log⁽ᴿ⁾ means R iterations of the binary logarithm. In particular one
nonadaptive batch requires Ω(n log n). With a linear expected comparison
budget the worst-case number of rounds is at least log* n − O(1).
The latter conclusion also holds up to a constant factor for the
worst-input expected number of rounds.

## A binary matroid and its hidden subcubes

Use one coordinate vector e_S per subset S of [d]. Give the matroid
two labels at each subset, with columns over the binary field

    a_S = e_S,      b_S = ∑_{U ⊆ S} e_U.

The two lists are bases by triangularity. The two labels at the empty
set are distinct parallel elements. In the hard distribution each pair
appears consecutively, a_S first, and the order of the pairs extends
inclusion. Thus greedy always takes all the a labels. Even knowing this
candidate for free leaves the problem of certifying it.

A subcube fixes some coordinates and lets the other t vary. Suppose
its pairs occur consecutively and the transcript contains no comparison
between distinct pairs in this subcube. Call it clean. Cross-boundary
comparisons permit arbitrary rearrangement inside the subcube, provided
a_U still precedes b_U for each pair.

**Swap witness.** For every cover S ⊂ T in a clean subcube there is
an edge between a_S and b_T. Keep all earlier pairs before the subcube.
Inside it put all pairs indexed by proper subsets of T except S first,
then a_T. At this point both a_S and b_T are available. We may take
them next in either order, then finish the subcube respecting pair
orientations, and leave everything later unchanged.

Indeed, all pairs before the subcube form a downset in the Boolean
lattice. Together with the indicated proper subsets inside the subcube
they still form a downset, since T covers S. Every proper subset of T
other than S has now occurred. The columns processed so far span exactly
the coordinate space on this downset and T. Modulo this span both a_S
and b_T equal the same nonzero vector e_S. Their adjacent swap therefore
changes the minimum basis. The two witnessing orders need not keep
pairs consecutive.

Consequently, at a vertex S with j ones among the t free coordinates,
a_S has degree at least t−j and b_S has degree at least j. The fraction
of labels in a clean subcube that can have degree at most k is at most

    p(t,k) = 2^(−t) ∑_{j=0}^k binom(t,j).

This is the point of hiding a subcube. A single hidden partner per
label would be compatible with bounded degree.

## One round

Choose t coordinates uniformly without replacement. Order the pairs
lexicographically on all other coordinates, zero first, breaking ties
lexicographically on the t chosen coordinates. The tied groups are
contiguous subcubes of dimension t. A fixed comparison between distinct
pairs hits the interior of a subcube only if every coordinate where
their indices differ was chosen. Its probability is at most t/d.

Mark the entire subcube for each hit, counting repeats if convenient.
With Q comparisons, the expected number L of low-degree labels obeys

    E L ≤ n p(t,k) + 2^(t+1) (t/d) E Q.

This includes randomised batches because the input coins are independent
of the algorithm's coins. Choose t constant with p(t,k) ≤ δ/2. An
expected δn low-degree labels require Ω(nd) expected comparisons over
the input distribution, hence at least that many on some fixed input.

## Multiple rounds

Fix integers d = d₀ > d₁ > ⋯ > d_R ≥ 1. Recursively generate an
order. At each depth i parent subcube choose dᵢ₊₁ of its dᵢ free
coordinates uniformly and independently of all other choices, conditional
on its free coordinates. Order the children lexicographically by the
remaining free coordinates, zero first. Recurse inside each child.
At depth R finish lexicographically. Every subcube in this construction
is contiguous and the full order extends inclusion.

Start with the whole cube clean. Immediately after batch i+1, within
each surviving depth i parent, discard every child hit internally by
a comparison of distinct pairs in that batch. All other children of
surviving parents remain clean. Descendants of discarded cubes never
return.

For the probability argument expose all splits down to the current
parents and the entire interiors of all previously discarded cubes.
Keep the interiors of surviving parents unexposed. This suffices to
reconstruct all past answers. Comparisons across a parent boundary use
only block order, and the only comparisons internal to a surviving
parent were within pairs. Inductively, after fixing the algorithm's
coins, the next batch is determined before exposing the fresh splits
inside surviving parents. Exposing those splits determines the children
to discard. Revealing their interiors answers all remaining queries
without inspecting any surviving child's interior.

Thus each query in batch i+1 hits a new child internally with conditional
probability at most dᵢ₊₁/dᵢ, counting only queries between distinct
pairs of a surviving parent. Charging the entire child per hit gives

    E L ≤ n p(d_R,k) + ∑_{i=0}^{R−1} 2^(dᵢ₊₁+1) (dᵢ₊₁/dᵢ) E Qᵢ₊₁,

where Qᵢ₊₁ is the batch size. Empty batches are allowed. The exposure
is only part of the proof. The algorithm sees its comparisons.

For fixed R, choose dᵢ₊₁ = floor((log dᵢ)/2) for all but the last
split. Choose d_R constant with p(d_R,k) ≤ δ/2. For sufficiently large
d this gives strictly decreasing dimensions. The last coefficient is
O(1/d_{R−1}). Each previous coefficient is at most (log dᵢ)/√dᵢ,
which is O(1/dᵢ₊₁) and hence O(1/d_{R−1}). Since d_{R−1} has order
log⁽ᴿ⁾ n, the theorem follows.

## How many rounds with linear work?

Suppose the expected total cost on every input is at most Cn. Now use
dᵢ₊₁ = floor((log dᵢ)/2) at every split. Choose a constant T ≥ 4
large enough that p(t,k) ≤ δ/3 and C(log t)/√t ≤ δ/3 for all t ≥ T.
Whenever d_R ≥ T the bound gives E L ≤ 2δn/3. Hence the algorithm
needs more rounds than the last depth with dimension at least T.

At that last depth s, d_s < 2^(2T). For each preceding split,
3dᵢ ≤ 2^(3dᵢ₊₁) since dᵢ₊₁ ≥ 4. Iterating gives
log* n ≤ log*(3d) + 1 ≤ s + log*(3d_s) + 1. Thus s ≥ log* n − O(1).

If only the worst-input expected round count B is bounded, truncate
after ceil(2B/δ) rounds. Markov's inequality loses at most δn/2 expected
low-degree labels on any input, and truncation cannot increase cost.
Apply the preceding argument with target δ/2 to obtain B = Ω(log* n).

An exact Las Vegas solver leaves every label isolated since a remaining
edge witnesses two possible answers to the same transcript. The bounds
therefore apply with k = 0 and δ = 1. They leave open the possibility
of linear comparisons with sufficiently many adaptive rounds.

## Even prediction needs adaptive comparisons

The distribution above makes the answer constant, so an uncertified
predictor could succeed without comparisons. Change only the final
blocks. The same fixed-R lower bound holds for the
[constant-error prediction task](../repair/PREDICT.md), even with the allowed
mistakes. This time the proof uses actual uncertainty in the answer.

Take d_R = 1. Each terminal block has two indices S ⊂ T differing
in one coordinate. Choose independently and uniformly between

    a_T, a_S, b_T, b_S          and          a_T, b_T, a_S, b_S.

All within-pair comparisons still give the same answers. The ordering
of the blocks extends inclusion between blocks in the following sense.
If U ⊆ W are in different blocks, at their first separating split the
fixed coordinates put U's child first. Hence every proper subset of T
except S is in an earlier block. Completed earlier blocks span exactly
their coordinate subspace, since they form a downset and contain all
their a columns. Modulo that subspace the four columns are

    a_T = e_T,    a_S = e_S,    b_T = e_T + e_S,    b_S = e_S.

Greedy takes a_T and whichever of a_S and b_T comes first. The two
orders have identical effects on all subsequent blocks.

Run the same exposure argument, marking a terminal block lost if it or
any ancestor was discarded. The expected number Z of labels in lost
blocks satisfies

    E Z ≤ ∑ 2^(dᵢ₊₁+1) (dᵢ₊₁/dᵢ) E Qᵢ₊₁.

Conditional on the exposed history and algorithm coins, each surviving
block still has a fair hidden bit, even if the algorithm is told all
block identities after the last batch. Whatever subset it predicts on
the two alternatives, the expected symmetric difference on those two
labels is one. Since the prediction and optimum have equal cardinality,
the number k of missed winners is half their symmetric difference. Thus

    E k ≥ (n − E Z)/8.

A guarantee E k ≤ n/96 on every input forces E Z ≥ 11n/12. Using the
same intermediate dimensions as in the fixed-R proof gives the same
Ω(n log⁽ᴿ⁾ n) expected comparison bound. In fact any fixed error rate
strictly below 1/8 suffices. For a linear budget use the previous
log-star schedule down to a large constant dimension and add one final
split to dimension one. Its coefficient is at most 4 divided by that
large dimension. This again gives Ω(log* n) rounds, also in expectation
by truncation (each truncated run costs at most n/2 extra misses).
