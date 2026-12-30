# Let the sampled rows choose the auxiliary matroid

[Sampling proposed winners](TARGET_SPONSOR.md) screens menus whose sampled labels can each activate two rows and revoke earlier suggestions.

[Independent depth limits](BATCH_CAPS.md) remove the growing loss factor. For arbitrary matroids we can screen menus by O(n/log n) actual outsider wins in expected linear comparisons.

[Bounding the information in old batches](BATCH_MEMORY.md) removes another logarithm from the menu loss factor for arbitrary matroids.

[Contracting whole batches](BATCH_REBUILD.md) improves (1a) to order n/(log n · log log log n) without any restriction on the projected matroid.

[Guessing winning gaps](RELEASE_GAPS.md) learns many competitor directions at once and handles different local deadlines in a common scan.

[Ordered release tests](ORDERED_RELEASE.md) learn a different pool of competitors for each candidate and can reuse any subset in the next pass.

The [flat menu](../certificates/FLAT_MENU.md) asks for a public
closure in which a useful deletion has low rank. Here the original
matroid supplies it, **after sampling**. We pay rank for the
competitors, however many there are, and recover actual winners
without deleting them from the original problem.

## A sufficient condition with no auxiliary data

Fix an n-element matroid M. Minimise with strict prices and count
only comparisons. Give a menu of reference bases B with log menu
size at most Dn/ℓ, where ℓ = ceil(log₂(2n)). The menu can use a
preparation, charged separately. For X ⊆ B let N_B(X) be all
outsiders that can replace and beat some row in X. Set

    h_B(X) = r_{M/(B−X)}(N_B(X)).

For any fixed C,D,ε > 0 we can certify in expected O(n) comparisons
a subset W of the actual optimum with

    E |W| ≥ max{ |X| : B listed, X ⊆ B, h_B(X) ≤ Cn/ℓ } − εn.    (1)

No bound on |N_B(X)|, no private-degree condition and no encoding
of X are needed. Neither the reference nor the rows are supplied
by an adviser. Picking the reference is the point. For one given
basis the [release cube](RELEASE_CUBE.md) already handles a more
generous loss budget.

Thus on the [five-base instances](../prediction/WIDE_CAP.md) it
suffices to prepare such menus in expected linear comparisons with
a linear expected maximum in (1). Take ε sufficiently small, retry
for a linear certified count, and use the reduction with no deletion.
On the [negative sequence](../certificates/PAID_MENU.md) this maximum
must instead have expectation o(n) for every fixed C,D and every
linear-cost preparation. Indeed otherwise truncating the experiment
at a sufficiently large constant times n retains a linear expected
count along a subsequence, contrary to the bounded game.

A second sufficient condition uses the **actual** number d_B(X)
of winning outsiders after contracting B−X. This can be much
smaller than h_B(X). The same guarantee holds with the condition

    d_B(X) ≤ Cn/(ℓ log₂(2ℓ)).                                 (1a)

We can compete with both benchmarks in one run. There is also a
version in which different pieces of X pay separately and even
overlapping pieces can contribute.

## Release and amplify on the same sample

Take a common Bernoulli sample S of the ground at rate p = K/ℓ
and sort it. Put m = pn. K is a sufficiently large constant.
Work for large n with p < 1. For smaller sizes sort directly.
For each B put R = B ∩ S, contract B − R and keep all outsiders.
Write F_B(R) for the free winners of this release, and

    W_B = {x in B : x wins in F_B(R ∪ {x})}.

All these nominees are actual winners, by diminishing returns.
Exactly R ∩ W_B are the row winners of the release. We will
compute W_B only for the chosen basis.

For each fixed B, **conditional on W_B**, the coins on W_B are
independent Bernoulli p. Indeed if x nominates itself, toggling its
coin preserves the whole nomination set by
[release stability](RELEASE_CUBE.md#the-exact-law). So, fixing all
other coins, the entire cube on W_B stays free. Consequently

    |R ∩ W_B| given W_B has law Binomial(|W_B|,p).

For any fixed small η > 0 the probability of exceeding p|W_B|+ηm
is at most exp(−η²m/3) for η ≤ 1 by Bernstein. Choose K large
against D/η². Except with exponentially small probability in m,

    |R ∩ W_B| ≤ p|W_B| + ηm      for every listed B.            (2)

The bases must be fixed before the sample. Within each basis we
may now design the tests using the entire sorted sample and even
additional public comparisons. **No uniformity cost for the tests
enters (2).** If |S| > 2m sort the whole input and return its
optimum. The binomial tail pays for this in expectation.

## The sample benchmark

Here is the simplest test. For a subset T ⊆ R use the matroid
Q = M/(B−T) with contracted elements kept as loops. For outsider y
ask if it is cheaper than the dearest row in T it can replace.
This is one comparison on the common sorted chain. The positive
keys are exactly N_B(T). Contract all positive keys in Q and
run greedy just on T in the known order. This leaves

    |T| − h_B(T)

row winners. They win in the release. Every uncharged outsider
is spanned by cheaper rows of T, and contracting the charged keys
only makes winning harder. If X is any witness in (1), take
T = X ∩ S. Then h_B(T) ≤ h_B(X) by inclusion and further
contraction. On average this test scores at least p|X|−Cn/ℓ.

More generally give at most exp(O(m)) plans in total on the small
sample event, including an empty fallback. Within a plan choose
one B and any collection of quotients Q of its release. A quotient
preserves every old spanning relation. On each Q take T ⊆ R
spanning Q and make the following test for each y outside T.

* Find the shortest prefix of sorted T spanning y in Q. A loop
  never tests positive. Otherwise test y against the final label
  of this prefix. Positive means y is cheaper. Thus y is positive
  exactly if the actually cheaper T labels do not span it.
* For y in R outside T, we already know the answer. Initialise
  the charged set with these positives. Other tests concern
  outsiders only. Write N_Q for all positives.
* The plan scores the size of the **union**, over its quotients,
  of the greedy row sets on T after contracting N_Q in Q.

Allow sum of quotient ranks ≤ Am for any fixed A. In fact only
the sum of the actual ranks r_Q(N_Q) has to meet this bound for
the benchmark plan. Equivalently give a separate budget on the
number of successful additions to the lists below. All tests,
including the quotients, must be specified before the learner's
fresh coins. The score uses the true hidden order.

Let V be the maximum eligible score on this sample, zero on
overflow. The more general conclusion is

    E |W| ≥ E V / p − εn.                                      (3)

For example use every subset of R and every partition of that
subset into consecutive pieces in its induced order. This takes
at most 3^|R| plans per basis. One can also use any public
partition intersected with the chosen subset. For disjoint pieces
the scores simply add. Overlapping projections need only count
each row identity once.

## Learning one plan

Use a grid of scores 0, ηm, 2ηm, … through 2m. For a trial keep
one state per plan. In place of N_Q it has a growing set H_Q of
observed positives initialised as above. Compute its optimistic
score with H_Q throughout. It decreases by set inclusion of every
local row answer, by diminishing returns. Drop states falling
below the grid level or exceeding the rank budget.

At a state, outsider y requests the **dearest** threshold among
tests where y is not spanned by H_Q. Skip blank thresholds. On
a hit add y to the corresponding H_Q, choosing one in a tie.
This raises the summed rank by one. All these thresholds are
comparable for free, even across unrelated bases and quotients.

Use the [prefix probes](../certificates/PAID_MENU.md#finding-such-a-state).
Start with equal weights of total one. Save the normalised
distribution before each of T₀ fresh uniform label draws. For a
draw y order states by decreasing request, blanks last. Probe the
last threshold of the shortest prefix of mass at least τ. On
success mark the entire prefix and continue on the suffix with
the same frozen masses. Stop on failure, blanks or insufficient
mass. Missing positive mass is at most τ. For each marked state
perform its own addition and halve its weight, discarding invalid
states. Non-outsiders of a state have no request there.

At the level rounded down from V some plan survives all rounds.
Its score never falls below its true score, and its charge never
exceeds Am. For L initial plans put P = 1 + ln L + Am ln 2.
The surviving weight is at least exp(−P), hence total marked
mass over all rounds is at most 2P. Take

    τ = η²m/(2n),       T₀ = ceil(4Pn/(η²m)).

Cap each level at ceil(T₀ + 2P/τ) comparisons, skipping empty or
aborted trials. The good level survives. Choose a uniform round
and a state from its saved distribution. The expected number v
of **distinct labels** still testing positive in some unspanned
request is at most n(2P/T₀ + τ) ≤ η²m. This holds conditional
on the sample and plans. All caps are O(n). Round P upwards to
an integer if desired.

## Why one outstanding key costs only once

Read all outstanding keys of the chosen state with at most n
comparisons. Subtract v from its optimistic score. Keep the
largest such lower bound across grid levels, including zero.
Its conditional expectation is at least V − ηm − η²m.

To see validity temporarily remove those v outsiders from the
**common release**. The T sets are untouched. In each quotient,
each remaining non-T label is now either spanned by H_Q or
spanned by cheaper T labels. Thus at each target x all surviving
predecessors lie in the closure of H_Q together with the cheaper
T labels. An optimistic winner at x raises rank even over this
closure. It therefore wins in the restricted quotient and by
quotient lifting in the common restricted release. Take the union
of these winners **before restoring the keys**. At most v of them
can be displaced since adding one element displaces at most one
greedy winner. This proves that the lower bound is at most
|R ∩ W_B|, irrespective of the number of overlapping tests hit by
a single key. Computing the bound needs no release solver.

## Cashing out

Solve the chosen release exactly. Its rank is at most 2m. This
takes expected O(n) comparisons by asking at most 2m adaptive
[set minima](../certificates/RANK_PILOT.md#a-useful-adaptive-primitive),
each outside the span of the accepted labels. Alternatively use
[flat splitting](../general/FLAT_SPLIT.md). One batch of
[cocircuit minima](RELEASE_OVERLAP.md#the-algorithm) at the
completed basis gives W_B. This is the only release we solve.
On abstention return nothing.

By (2), on the good event the achieved lower bound divided by p,
less ηn, is at most the output count. The lower bound is at most
2m, so the exceptional event costs o(n) in expectation. This
proves (3) with error (2η+η²)n + o(n). To get (1), use all subsets
T as above. The sample overflow event loses o(m) expected score
even bounding the unscreened score by n. Choose η small and K so
large that C/K and all errors together are below ε.

## Competing with actual losses

For every T ⊆ R try contracting B−T and then any set J of at most
s = floor(Cn/(ℓ log₂(2ℓ))) outsiders. T still spans this quotient.
The number of choices of J has log O(s log(2n/s)) = O(m) for
fixed C, with just one choice at s = 0. No weights on J are needed.

Given X as in (1a), take T = X ∩ S. The outsider winners J after
contracting B−T persist on releasing X, so |J| ≤ d_B(X). Every
other outsider is spanned by cheaper winners there. After further
contracting J, the earlier T labels alone span it, and members of J
are loops. There are no positive keys. The score is |T|−|J| since
J is independent in the first contraction. This proves (1a) by
the same expectation argument. The logarithmic loss comes from
naming outsiders, and would disappear with a public pool of O(m)
possible names per plan containing such a J. The pool can depend
on the sample and its order.

## A limit of the rank estimate

In a binary vector space take rows e₁,…,eᵣ. Insert the outsider
z = Σ eᵢ before all rows, and put z+eᵢ immediately after row i
for 1 ≤ i < r. Greedy takes z and the first r−1 rows. Yet for
every nonempty T the projected neighbours span all of T. Indeed
z projects to the all-ones vector on T. For each i in T except
its last index, z+eᵢ still beats the last row and together with z
spans eᵢ in the projection. Thus every simple test scores zero,
even on disjoint pieces. Only one outsider wins and one row loses. In this example contracting the globally cheapest
element z as an additional quotient immediately fixes the problem.
On T = R all remaining outsiders are spanned by earlier rows in
that quotient, giving max(0,|R|−1) points. Selecting effective
quotients in general remains open.

[Lean](../../LinearMatroid/ReleaseScreen.lean) checks row lifting
from local spans, monotonicity, the single restoration charge,
the forced-coin expectation identity for an independent fresh
release and transfer arithmetic. The same-sample argument uses
[release stability](../../LinearMatroid/ReleaseCube.lean). The tail
bound, learner, quotient construction and composition are written
proofs.

[Binary checks](../../scripts/check_release_screen.py) cover 384
representation/order pairs in rank two, including common restoration
over overlapping tests. They also check the zero-score example
through rank eight. They do not simulate the learner.
