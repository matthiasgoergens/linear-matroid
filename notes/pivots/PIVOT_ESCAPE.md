# How many actual competitions can many pivots catch?

[Direct gap search](DIRECT_GAPS.md) extends the range to a tower of pivots and bounds all cheap slice components.

[Reading the gaps backwards](GAP_REPLAY.md) gives another proof without Gaussian estimates and charges entropy only for the exit dates.

[Conditional hardness](../prediction/CLEAN_POSTERIOR.md) gives a further linear-cost cleanup after which every surviving gap is hard under its induced input law.

[Closing whole cells](../general/CELL_CLOSING.md) also handles dividers chosen in hindsight and counts whole easy components.

Suppose the general Las Vegas comparison bound fails. Take the
[local record prior](../prediction/LOCAL_RECORD.md) of price a, so
R = 1/a tends to infinity and is within constant factors of the
worst comparison rate through the chosen size ceiling. All expectations
below include this prior. The matroid has n labels, no loops or
coloops, and a strict cheap-first order.

For each x, scan the other keys until they first span x. Call the
last key y(x). The winner bit of x is the comparison x < y(x).
Let I(x) be the **closed interval of labels** between them in the
actual order, including both. This concerns real competitions,
independently of any sampling law for synthetic priorities.

**Theorem.** There is an absolute c > 0. Choose and sort up to k
pivot keys by **any adaptive algorithm** using expected P comparisons,
where

    log₂(2 + log₂(k+1)) ≤ c R.

Then the expected number of x whose I(x) contains even one pivot is

    O((n+P)/R).                                                (1)

The algorithm may know the prior. It need never report which
intervals it hits. For example one can afford doubly exponentially
many prescribed pivots in R, subject also to k log₂(2k) = O(n) for
sorting them. Alternatively the pivots may come from a preliminary
comparison transcript that already puts them in order.

There is a second conclusion. In O(n+P) expected comparisons including
preparation, locate **all but O((n+P)/R) labels in expectation**
in the exact gaps between pivots. The omission set is known. At
log₂(k+1) = O(R) one can locate every label at that cost by binary
searching the omissions. Unlike the [slack code](SLACK_CODE.md), no
hypothesis on the sum of the prefix slacks is needed. This is a
distributional statement on the record, not a bound on every order.

## The record budget pays for looking ahead

Write C for the total expected cost including preparation. The record
gives two bounds for any experiment of this cost, including one
using the prior. Put G equal to the original optimum.

* Expected squared movement of the membership marginals is O(aC).
* If we guess w distinct membership bits with e errors then
  0.1735 E w ≤ aC + 2.001 E e.

Both bounds hold on the original problem. Conditional problems
encountered below need not themselves be records.

Use the [stopped path simulator](../channels/STOPPED_PATHS.md) with a
balanced binary tree for the gaps, isolating each pivot as a singleton
bucket. Testing against a boundary costs at most one comparison, with
ties by identity. Let D ≥ 1 bound the depth, D = O(1+log₂(k+1)).
Put b = log₂(2DR). Work for sufficiently large R. The client sees the
preparation and its own requested answers, never private lookahead.

Start with the whole matroid. At a node with m active labels ask
for the side of each. Let A be the left set, always a prefix. Under
the conditional law before this request let T be its entropy in bits,
θ = T/m, and g the expected total squared movement in **this minor's**
winner probabilities on learning A. Skip empty nodes.

1. If θ < 1/(DR), do nothing further here.
2. Otherwise put B = log₂(2/θ) ≤ b. If g > c₀ T/B, again do
   nothing further.
3. In the remaining case apply the [single ramp prediction
   lemma](../general/CHANNEL_RAMPS.md#4-compare-at-the-larger-price)
   with its [retention improvement](../channels/CHANNEL_RETENTION.md).
   Given A it predicts u labels with conditional E u ≥ Ω(T),
   conditional mean errors at most E u / 128 against this minor,
   and O(b E u) further expected comparisons. Here c₀ is the
   absolute trigger constant. Both expectations average over A.

Remove predictions, contracting guessed winners and deleting guessed
losers. Use the known split of the rest to make two ordinary ordered
minors. Recurse, stopping at the gap or singleton leaves without
solving them. Split answers remain correct regardless of earlier
mistakes. Even removed pivots can still serve as search boundaries.

Let U be the expected total removed, F the expected total local
mistakes, and J the expected sum of g. Thus F ≤ U/128.

**First charge.** Keep frozen guesses and use the exact optima in
all pending minors for analysis. A fixing with e local mistakes
changes at most e other answers by [batch forcing](../prediction/BATCH_SPILL.md).
Splitting is exact on the resulting order. By the triangle inequality
this vector ends within 2F expected Hamming distance of G. Report
only frozen guesses. The record gives

    0.1735 U ≤ aC + 2.001 · 2F,       hence U = O(aC).

**Second charge.** Maintain the sum of conditional membership
variances in pending minors. Write V₀ for the initial sum before
preparation and V₁ for the expected final sum. Learning a split
saves at least g in conditional expectation. Other revelations can
only save more on average. Removing coordinates costs nothing, and
changing the residual optimum adds at most F in total expectation
since p(1−p) is 1-Lipschitz. Thus V₁ + J ≤ V₀ + F.

Restore the frozen guesses, which have zero conditional variance.
The conditional variance sum of the original answer at the end
averages at most V₁ + 2F by the same Lipschitz bound. Its drop
from V₀ is O(aC) by the record, also for the coarser client transcript
by total variance. Consequently

    J ≤ O(aC) + 3F = O(aC).

This comparison **at the end** avoids paying for the same spill
at every later split.

**Close the estimate.** Across all nodes the first case spends at
most n/R bits because the sum of m is at most nD. The second
spends O(bJ), the third O(U). The extra comparisons cost O(bU)
and contribute at most that many additional bits. Given the
preparation and independent coins, the terminal paths are determined
by the client answers. The path lemma therefore gives

    C ≤ P + O(n + b(J+U)) ≤ P + O(n) + O(baC).

The last coefficient is below 1/2 for small enough c in the depth
hypothesis and large R, since log₂ R = o(R). This proves the gap
search bound. In fact the expected conditional entropy of the
terminal paths given preparation and coins is O(b(n+P)/R).

## Recover the interval bound without locating the omissions

Let Z be the omitted labels and A the rest. Use only the known
bucket of each live x. Let Lₓ contain live labels in earlier buckets
and Hₓ those in earlier or equal buckets except x. Make these reports
using the **original** rank function.

* Guess winner if Hₓ does not span x.
* Guess loser if Lₓ ∪ Z spans x.

Break conflicts arbitrarily. If x precedes y(x) and a pivot hits
I(x), the full bucket of x ends before y(x) since pivot buckets
are singletons. The first test succeeds. If y(x) precedes x, the
full earlier buckets already span x, so the second succeeds. This
also works when the pivot itself was omitted.

The first report implies x wins with all Z deleted. The second
implies x loses with all Z contracted. Those two answers bracket
the truth on A and differ at exactly

    r(A) + r(Z) − r(E) ≤ |Z|

labels, by the [rank sandwich](../../LinearMatroid/LocalOrder.lean).
Thus **all** incorrect reports together cost at most |Z|. Applying
the record again gives O(aC + U) expected reports. At most |Z|
more intervals can be hit among omitted labels. This proves (1).

## A distribution-free choice of sampling weights

For **any** public probability vector q on the labels, take k
independent draws and sort the distinct pivots. Assume k log₂(2k)
is O(n) and the theorem's depth condition holds. Conditional on
the actual order the hit probability is 1−(1−q(I(x)))^k. Hence

    E Σₓ min(1, k q(I(x))) = O(n/R).

Indeed 1−exp(−t) ≥ (1−1/e) min(1,t). Uniform q puts all but
O(n/R) expected labels within n/k positions of their threshold
partner. The bound also holds for q supported entirely on a
suspected set of rivals. One may choose q after linear expected
preparation with fresh sampling coins. The exceptional labels need
not be the same for different choices.

## One observable exception set for all sampling laws

There is a stronger simultaneous form. Allow a preliminary transcript
T costing O(n) in expectation. Under the same restrictions on k ≥ 1,
another O(n) expected comparisons identify a set Z* with

    E |Z*| = O(n/R),
    E max_y E[ #{x outside Z* : y in I(x)} | T ] = O(n/(kR)).

The inner expectation includes the unseen order and the new algorithm's
coins. Thus a rival can be chosen after T, before the new comparisons.
For every distribution q chosen from T, the **unclipped** expected sum
of q(I(x)) over x outside Z* is O(n/(kR)), with the same Z*.
This includes q uniform on any suspected group of rivals.

To see this, conditional on T greedily choose k pivots. At each step
maximise the expected number of *new* intervals hit, integrating over
orders given T. This requires zero weight queries. Keep the same
conditional law throughout. Every step gains at least the largest
expected load of any one label on intervals still unhit at the end,
since the uncovered families only shrink. Hence that largest load
times k is bounded by the conditional expected number hit in total.

Sort the chosen pivots and run the gap search. Mark all omissions
and all labels getting either optimistic report as Z*. The proof of
(1) bounds their expected number by O(n/R), and they include every
interval hit. This proves both estimates. The simultaneous inequality
does not condition on the resulting Z* or gap addresses. A rival
chosen using these extra data could concentrate more load.

This leaves a specific obstacle. The hard prior would hide almost
every competition **inside** the gaps even though we can learn almost
all gap addresses cheaply. Nothing here bounds the cost of resolving
those internal competitions or iterating the search indefinitely.

[Lean](../../LinearMatroid/PivotEscape.lean) checks the rank implications
for the two reports, containment of errors in the sandwich discrepancy,
and the end variance, absorption and escape arithmetic. The channel
lemma, prior construction, entropy and expected-cost arguments remain
written mathematical proofs.
