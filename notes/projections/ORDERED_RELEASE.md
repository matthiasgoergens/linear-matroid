# Learn the effect of competitors in a prescribed order

[Discounted records](RECORD_SCAN.md) can afford a logarithmic number of changes per class when the earlier changes are more frequent.

[Learning gaps in parallel](DATE_REPLAY.md) pays a rank increment per date during training and only the actual losses after replay.

[Guessing winning gaps](RELEASE_GAPS.md) learns many competitor directions at once and handles different local deadlines in a common scan.

[Screening releases](RELEASE_SCREEN.md) compares many bases by
sorting one sample of rows. To handle a small number of actual
losses it guesses the names of the winning outsiders. Here we
can instead **learn a pool of names per candidate during the
search**, and in a second pass keep any subset of that pool.

One consequence uses a public order σ on the labels. It can be
prepared by earlier comparisons. For basis B and X ⊆ B contract
B−X and consider the outsiders in order σ. Count an arrival if
it wins in the minimum basis on X plus all outsiders seen so far.
Call the total a(B,X,σ). The hidden order of prices determines
who wins, even if σ is unrelated to prices.

Let ℓ = ceil(log₂(2n)). Given a nonempty list of bases of log size
at most Dn/ℓ, for fixed C,D,ε > 0 we can certify a set W of
actual winners in expected O(n) comparisons with

    E |W| ≥ max{ |X| : B listed, X ⊆ B, a(B,X,σ) ≤ Cn/ℓ } − εn.   (1)

The same bound holds under an expectation over σ, with the maximum
inside the expectation. Choose σ before sampling. This does not require a bound on the rank
of the improving neighbours. The order is common to the candidates.
For increasing price order the count equals the actual number d of
outsider wins. Obtaining that order by sorting is too expensive.

## The dynamic test

Use the common sample S at rate p = K/ℓ with m = pn from
[the release argument](RELEASE_SCREEN.md#release-and-amplify-on-the-same-sample).
The bases are fixed before sampling. Sort S. At size above 2m sort
the whole input and finish directly. This costs expected linear
comparisons, including bounded small cases with p ≥ 1.

For every basis B and every T ⊆ R = S ∩ B consider one state.
Use the projection Q = M/(B−T). Start H empty. At outsider y ask

    Does y escape the span in Q of H and the rows of T cheaper than y?

This is one comparison with a sorted label. Use the last element of
the shortest T prefix spanning y together with H, taking a blank
negative if H suffices. On a positive answer add y to H. Each
addition increases rank by one, so |H| ≤ |T| ≤ 2m. A negative
answer remains justified at every later enlargement of H.

On the genuine path, if T ⊆ X, **each addition is an arrival
counted on X**. Indeed any earlier arrival cheaper than y is
already spanned by H and T rows cheaper than y. Thus y wins
on insertion with T released. Releasing X instead preserves the
win by diminishing returns. The charge lists themselves need not
be nested. Also every added key beats a fundamental neighbour in
T and the additions are independent in Q. Hence they cost at most
the earlier projected-rank bound h_B(T) as well.

## Branch on comparisons we did not make

There are L initial states with log₂ L ≤ c m for a constant c.
Give equal weights of total one. Process labels in order σ, skipping
row labels of a state by giving it a blank. For a fixed integer b
put τ = p / 2^(b+2). In one step use the frozen normalised masses.
Order the states by decreasing threshold on the common sorted list.
Take the shortest prefix of remaining mass at least τ. Test the last
threshold in it.

* On success the whole prefix tests positive. Halve those weights,
  make their additions, and repeat on the suffix.
* On failure the tested state and every later state test negative.
  The untested part before the failed state has mass below τ.
  If less than τ remains before a probe, this is the untested part.
  Treat blanks as known negatives.
* At every unresolved state keep **both** transitions, giving each
  child 2^b times the parent's weight. Record the position as a
  skip. Known negatives keep their weight.

One may cut equal thresholds arbitrarily and resolve any free ties.
No path is pruned. Guessed positives still raise rank because a
nonblank threshold requires that y escape the current H. In
particular the addition bound holds on every path, even a path
inconsistent with the prices.

Let u be unresolved mass and v known positive mass paid for by
successful prefixes. One step multiplies total weight by at most

    1 − v/2 + 2^(b+1) u ≤ exp(p/2 − v/2).

After n steps total weight lies between 2^(−2m) and exp(m/2).
The lower bound follows by following one child per initial state.
Thus Σv ≤ (1+4 ln 2)m. The comparison count after sorting is at most n + Σv/τ,
linear for fixed b. Every single path with s skips has weight at
least 2^(bs−2m)/L, so

    bs ≤ log₂ L + 2m + m/(2 ln 2).

Choose b large enough for s ≤ ηm, with η a small fixed tolerance.
Branching is important here. A skipped true positive can change
the state at every subsequent query. The good path reproduces the
whole genuine ordered scan, without an assumption about adversarial
subsequences.

## Reading the answer and repeating the pass

At a final path let U consist of its skipped outsiders. Remove U
temporarily. Every remaining outsider is spanned by H and its
cheaper T rows. Thus the greedy rows after contracting H win in
the restricted release, even if H includes absent labels. Indeed
their rank tests used a superset of the necessary spans in the
original projection. Restoring U displaces at most |U| winners.
Consequently

    |T| − |H| − |U| ≤ |R ∩ W_B|,

where W_B denotes the rows winning when individually added to R
in the release. This holds on **every** path. Keep the highest
lower bound. On the genuine path for T = S ∩ X it is at least

    |S ∩ X| − a(B,X,σ) − ηm.

Conditionally on W_B, the right side of the first inequality
counts a Bernoulli p sample of W_B by
[release stability](RELEASE_CUBE.md#the-exact-law). Simultaneously
for all initial bases it is at most p|W_B|+ηm except with probability
exponentially small in m, for K sufficiently large. Solve the
chosen release and one batch of nominations as in
[the cash-out step](RELEASE_SCREEN.md#cashing-out). Taking
expectations gives (1), since C/K and η can be arbitrarily small.
For random σ independent of S choose the witness X before S.

We may now start another pass **from every subset of H**, using it
as the initial contraction instead of starting empty. A prior skip
needs no repayment because we retest every outsider. There are
still exp(O(m)) states. For each starting state a binary tree with
at most ηm branch points on each path has at most 2^(ηm) leaves,
and there are at most 2^(2m) subsets per leaf. Use fresh equal
weights and adjust b to the new bound. Any fixed number of passes
is allowed, with different common orders. Each path certifies the
same lower bound using only its last pass and final H. We may
also keep the best lower bound seen. There is only one release
solve at the end.

## What random arrival gives

For fixed B,X and uniform independent σ let d_j count outsider wins
on X plus a uniform j-subset of the N outsiders. Then

    E a(B,X,σ) = Σ_{j=1}^N E d_j / j.                           (2)

Condition on the first j outsiders as a set. The last is uniform.
Since d_j ≤ min(j,d_N) by persistence of row winners on restriction,
this costs at most d_N(1+ln(N/d_N)) for d_N > 0, and zero otherwise.
This recovers the previous n/(ℓ log ℓ) loss scale and improves it
when the actual sum is smaller. One can use E a ≤ Cn/ℓ directly
in (1) for an X fixed before σ, by the expected score proof.

For example if only O(d_N) outsiders can ever win over restrictions,
then E d_j ≤ O(jd_N/N) and (2) costs O(d_N). The next example shows why
controlling actual losses alone requires a further idea.

## When the random pass charges almost every sampled row

Use binary direct sums of identical blocks. For a large integer s
take L = 2^(s²) rows per block, in s successive nonempty stages of
nearly equal sizes. They are coordinate vectors. Before stage i+1,
for i = 0,…,s−1, place 2^(si) copies of the vector vᵢ equal to the
sum of all rows strictly after stage i. Use strict prices even on
copies. Interleave different blocks arbitrarily while respecting
these orders.

Only the first outsider wins in each block. Every later vᵢ is v₀
plus rows already seen. There are fewer than L outsider labels per
block. With 2^L blocks we have ℓ asymptotic to L. Thus the number of
lost rows is Θ(n/ℓ), and at rate p = K/ℓ the expected sampled rows
per block tend to K.

With probability at least 1−s/(1+2^s) in a block the first appearances
of the types in a random scan are in decreasing i order. This follows
by comparing adjacent types in a random permutation. On that event
every occupied stage forces a charge. The first copy immediately
before that stage has a nonzero coordinate there. No earlier scan
type or cheaper row has that coordinate. For T = R the expected
excess of sampled rows over occupied stages is at most the expected
number of pairs sampled in one stage, O(K²/s) per block. The order
event is independent of the sample. Therefore the expected raw score
|R|−|H| is o(m). Even choosing arbitrary T ⊆ R cannot help because
its surplus over its occupied stages only decreases.

**Two passes fix this example for every scan order.** In each block
with T nonempty, consider the first scanned outsider having a nonzero
coordinate at the earliest occupied stage. It is charged because
no earlier scanned outsider or cheaper row supplies that coordinate.
Its projection is the sum of all T rows of this block. Keep just
one such seed per occupied block. Every outsider is now spanned by
the seed and cheaper T rows, so the second pass makes no additions.
The loss is at most one per block. The selector tries this subset
without knowing the stage structure. The example illustrates the
dynamic charge on the indicated reference, with no lower bound
on other methods.

One can remove all parallelism. Reserve the first s² rows of stage
one. For each i > 0 add a different subset sum of those reserved
coordinates to each copy of vᵢ, leaving v₀ unchanged. There are
enough sums, and the suffix beyond stage one distinguishes types
i > 0. No sum for i = 1 can recover v₀ since stage one has more than s² rows. All columns are
distinct nonzero nonunits for large s. The extra coordinates are
already cheaper at each such arrival, so still only v₀ wins.
The one-pass argument applies to every occupied stage containing
a sampled unreserved row, by using that coordinate. The expected
additional loss in the bound is at most ps² = o(1) per block.
For two passes take T to omit the reserved rows. Their contraction
recovers exactly the original projected example at that same
negligible cost.

[Lean](../../LinearMatroid/OrderedRelease.lean) checks persistence,
the coverage update, insertion into the larger release and the
branching arithmetic. The learning procedure, real estimates,
sampling and example are written arguments. Whether a bounded
number of passes can always handle O(n/ℓ) true outsider wins
remains open.


[The finite checks](../../scripts/check_ordered_release.py) test
insertion, guesses and restoration for rank-two binary instances
with two outsiders, and the two-pass seed argument for suffix
vectors through five stages. They do not test the mixture weights.

## Two passes for one outsider win per component

The suffix example has a general explanation. Work in the projection
on T and the outsiders. Write P(y) for the rows cheaper than y.
Suppose one label b suffices to span every outsider y together with
P(y). In particular this holds if just one outsider wins, by greedy.
Use **any** scan order and take its genuine path.

If H is empty we are done. Otherwise let h be the cheapest charge
in H, regardless of its position in the scan. Then

    y ∈ cl({h} ∪ P(y))    for every outsider y.

Indeed H is independent over P(h). Every charge escaped all earlier
charges in scan order together with at least this row prefix. As h
escaped P(h) and lies in cl({b} ∪ P(h)), exchange puts b in
cl({h} ∪ P(h)). This proves the claim for y dearer than h.

For cheaper y, put Q = {h} ∪ P(y) and P = {h} ∪ P(h). We know y
lies in cl(P) by the same exchange. The first pass gives y in
cl(Q ∪ (H−h)). Strip the extra charges one at a time. If removing
one destroyed this last containment, exchange would span the
removed charge by y, Q and the rest. Since Q ⊆ P and y lies in
cl(P), this contradicts independence of H−h over P. Thus y lies
in cl(Q) as required.

Take direct sums. Retain one such h in each component with charges.
The second genuine pass adds nothing. The learner does not have to
know the components or compare their charges to identify h. It
tries every subset and the good path is present. Hence (1) holds
with the arrival condition replaced by **at most Cn/ℓ outsider wins
in the release on X, at most one per direct summand**. Indeed after
further contraction of X−T the same spanning statements hold, with
the same paying outsiders. Summands with zero outsider wins incur
no charge. The sampled release can thus use the inherited decomposition.

[Lean](../../LinearMatroid/OrderedRelease.lean) proves the stripping
lemma and the pointwise oneSeed implication from these closure and
independence hypotheses. The application to direct sums and the
comparison analysis are written proofs.

### Two wins can hide a direction

For k ≥ 3 use binary unit vectors e₁,…,eₖ. The rows are
rᵢ = eᵢ + eᵢ₊₁ for i < k and rₖ = eₖ. The outsiders are
z = Σ eᵢ and hᵢ = eᵢ. Price order from cheap to dear is

    z, h₁, r₁, h₂, r₂, …, hₖ, rₖ.

Only z and h₁ win among outsiders, since each later hᵢ is spanned
by h₁ and earlier rows. Scan hₖ down to h₁ and then z. All hᵢ
are charged. The parity of the first i coordinates vanishes on
the earlier rows and already charged units but equals one on hᵢ.
Then z is covered. **No proper subset of H covers z** at its price.
So the second pass may need new charges even for two wins. Keeping
h₁ suffices to charge only z on that pass. This example rules out
extending the zero-new-charge lemma, leaving the small-score-loss
question for this example. [Window demands](RELEASE_WINDOW.md)
rule out small loss in general for two uniform scans.
