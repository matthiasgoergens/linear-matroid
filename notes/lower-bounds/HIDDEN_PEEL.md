# Even a losing label can count towards the short-proof target

[A common hidden deletion](COMMON_ERASURE.md) can have linear size
when the proofs use target-specific chains and blocks of linear total
length. Different guesses of the deletion can be combined.

[Posterior peeling](../prediction/POSTERIOR_PEEL.md) allows a common deletion of
unlikely winners before counting hidden exceptions. Two supplied
bases suffice even when the prediction can choose either polarity.

Minimise on a matroid of size n, in a strict order. Fix a transcript
P of m comparisons. Allow each label x to name **its own k other
labels to delete**. Give x credit if after those deletions at most
d further true comparisons suffice to prove x wins. Both choices
may depend on the entire order. The algorithm gets neither choice.
The deleted labels can still be used for comparisons.

**Theorem.** For fixed k,d and any η > 0, in expected
O_{k,d,η}(n log₂(2+m/n)) additional comparisons we can predict a
set W of winners with

    E[|W| − 96 |W − G|] ≥ g / 97^(k+1) − ηn,

where G is the true optimum and g is the number of credited labels.
There is no requirement that the deletions be compatible or that
any credited label actually win. In particular, on every input
given as two disjoint bases, exposing a positive fraction of
credited **labels** in expectation by expected linear comparisons
would suffice for [exact linear optimisation](../certificates/NOISY.md). Whether
that preparation is always possible remains open.

The obstacle is that one blocker can suppress thousands of wins.
Missing it in a noisy search can spoil all of them. The relevant
guarantee from [marking path levels](MARK_LEVELS.md) is per target.
We will use it on a moving target, chosen separately in the analysis
for each label we want to count.

## An equivalent rank test

Let ↑z include z and all its known successors in P. We can credit x
if there is a cocircuit C containing x with

    C ⊆ ↑x ∪ ⋃_{u in U} ↑u ∪ T,

where |U| ≤ d, every u in U is dearer than x, x is outside T and
|T| ≤ k. Indeed, the complement of this union does not span x.
Conversely use [redirection](REDIRECT.md#redirecting-arbitrary-certificates)
on the restriction with T turned into loops. In the original matroid
the complement of the displayed right side does not span x, so
extending a basis of that complement together with x gives the
required fundamental cocircuit. It is enough to check the rank test
in the analysis. Even the identities of the credited labels stay hidden.

For example prepare a linear number of arbitrary sets and learn their
minima together. For each x, **any** cocircuit through x covered apart
from x by d entirely dearer sets and k stray labels earns credit.
The stray labels can be cheaper or dearer. The sets can overlap and
their combinations need not be enumerated in the comparison budget.
One may again use every interval of unsorted lists of linear total
length. This combines the freedom of [short proofs](MARK_LEVELS.md)
with the allowance for actual competition in [nominations](../certificates/NOMINATION.md).

## Move the target

Start with all labels live. Run D = k+1 rounds. In each round apply
the one-sided algorithm of MARK_LEVELS to the restriction to the
live labels, making all removed labels loops. Use the original
transcript P on all n labels, proof budget d+1+k and error parameter
ε. Keep only live predictions Wᵢ and remove all of them for subsequent
rounds. Use fresh coins on every call.

Fix a credited x still live. Let y be the cheapest live member of
its witnessing C. It is at most as expensive as x, so is either x
or in T. For y use the endpoints

    (U ∪ {x} ∪ (C ∩ T ∩ live)) − {y}.

Every endpoint is dearer than y. The endpoints together with y cover
all live members of C by their upsets. The complementary live set
therefore does not span y, even if some members of U have already
been removed. This gives an ordinary short proof at y.

Conditionally on the whole history, the probability of missing this
particular y is at most ε by the filter argument in MARK_LEVELS.
There are at most k+1 possible first live members before x disappears,
including x. If x is still live after D rounds, some round missed its
first member. Thus the expected number of credited labels left is
at most Dεn, even when many are relying on the same y. An aggregate
bound on the number of missed short proofs per call alone would
not justify this step.

## Pay for just one round

Write hᵢ for the number previously removed and wᵢ = |Wᵢ|. Choose the
round maximising z = wᵢ − 96hᵢ, including the empty prediction at zero.
Then h₀ = 0 and hᵢ₊₁ ≤ 97hᵢ+z. In particular h_D ≤ 97^D z.
If eᵢ predictions are wrong in that round's restriction, at most
eᵢ+hᵢ are wrong globally by rank monotonicity and persistence of
surviving winners. Even after choosing the best round the actual
score is at least z − 96 ∑ eᵢ. Hence its expectation is at least

    (g − Dεn) / 97^D − 96Dεn.

Take ε ≤ min(1/2, η/(97D)). This procedure never has to check which
of its predictions were wrong.

## More than k exceptions

For any T put b(T) equal to the largest number of members of T
that win together in any order extending P. Replace |T| ≤ k by
b(T) ≤ k in the credit test. This time allow a prediction in **either**
polarity and score it against that polarity's true basis.

Choose S maximising |S|−97 b(S) by unweighted search. Put s=|S|
and b=b(S). As in [context suspension](../certificates/CONTEXT_SUSPEND.md), s ≥ 97b
and |T−S| ≤ 97 b(T) for every T. Remove S before starting and use
D=97k+1 rounds, with proof budget d+1+97k. Every credited target
outside S has at most 97k live exceptions at the start.

Use h₀=b and increase it by wᵢ each round. Restoration still costs
at most hᵢ because at most b original winners were in S. Include the
option of predicting S as losers at score s−96b. If a credited
label has not been removed at the end, count it in u. Then

    g + b ≤ s + h_D + u,        E u ≤ Dεn,
    g ≤ (97 + 2·97^D) z + u

by the [priced recurrence](../../LinearMatroid/ContextSuspend.lean).
The selected score is again at least z−96 ∑ eᵢ. Positive linear
coverage on **all matroids** therefore suffices here by noisy
contraction and deletion. For **two supplied bases** use the partial
version of [shared padding](../structure/SHARED_PADDING.md) instead. The score
only improves on lowering the penalty from 96 to 64/5, and that
transfer accepts either polarity.

## A separation on one fixed transcript

There are binary matroids on two supplied bases where **half the
labels get credit with d=1 and k=2**, but only o(n) labels have
ordinary proofs of any fixed length, even counting both polarities.

Take a simple connected graph with v vertices, r edges, girth
greater than h, edge connectivity at least h and r ≥ hv. Use h
tending to infinity and r arbitrarily large for each h. On the r
edge coordinates take the following binary columns.

* X consists of the r unit columns.
* V consists of the vertex stars with one vertex omitted. They
  are independent by connectivity.
* Y completes V to a basis. Choose each new column outside the
  current span and outside all sums of at most h−1 previous columns,
  counting X too. At least half the ambient vectors are outside the
  span and only O_h(r^(h−1)) sums are forbidden.

Use the order V, X, Y, with any internal orders. Supply only the
comparisons from the cheapest member of Y to the rest of Y.
For every edge unit x its fundamental cocircuit at X consists of x,
at most two endpoint stars and some Y columns. Deleting the stars
in this cocircuit and comparing x with the minimum of Y suffices.

On the other hand a true winning proof for x using d comparisons
could use no earlier star as a dear endpoint. Thus its witnessing
cocircuit avoids V and uses at most d+1 units. A binary cocircuit
is the support of a row combination. Vanishing on V says that the
chosen edges have even degree at every vertex, including the omitted
one by parity. A nonempty such set has more than h edges. This rules
out all fixed d for large h. No Y label wins since X came first.

There are no short losses either. Every nonempty combination of the
stars has support on at least h coordinates by edge connectivity,
so cancelling it with units needs at least h units. A short dependence
using Y was excluded by construction. Every known downset has size
at most two. A loss proof with d extra comparisons would by redirection
yield a circuit of size at most 2d+2. Only the v−1 stars remain as
possible labels with short ordinary proofs.

For existence of the graphs take N vertices and independent edges
of probability N^(−1+1/(2h)), for fixed h ≥ 3. Expected edge count
is of order N^(1+1/(2h)), and the expected total cycles of lengths
through h is O_h(√N). Choose a realisation with edge count minus
these cycles greater than hN and remove one edge per short cycle.
A vertex-minimal induced subgraph with r ≥ hv has more than h
edges across every nontrivial cut by minimality on its two sides.
To ensure arbitrarily large v at fixed h one can start with a larger
density requirement in this construction.

This separates the two tests on the **given** comparisons. It is
not a lower bound on preparing better comparisons. The supplied
basis X itself has few improving neighbours per row in this example.

## Checks

[Lean](../../LinearMatroid/HiddenPeel.lean) checks the redirected proof at
the first live label, exhaustion of the short list, the priced budget
and the score correction. [The exhaustive test](../../scripts/check_hidden_peel.py)
uses exact short-proof sets on small binary examples with scaled
penalties. The conditioning argument, graph construction and overall
cost are mathematical proofs.
