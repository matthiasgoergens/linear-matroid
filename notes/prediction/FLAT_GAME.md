# Strict balance and flat prefixes together, even for one report

[Scalar blocks](../lower-bounds/SCALAR_BLOCKS.md) now give polynomial startup cost even on strictly balanced binary matroids under these promises.

[Hidden affine fibres](../lower-bounds/HIDDEN_FIBRES.md) raise the binary startup bound to 2^Ω(√log n) under these same promises.

[Scrambled field symbols](../lower-bounds/FIELD_REPORTS.md) rule out even polynomially small report caps, with an exponent depending on the prefix promise.

[A logarithmic startup cost](../lower-bounds/TORUS_REPORTS.md) rules out winning this test with a sublogarithmic cap on reports.

Fix any integer d ≥ 1. Work with strict orders, free structural work
and Las Vegas optimisation. In the [winner-only game](STRICT_GAME.md)
we may impose **all** the following requirements simultaneously.

1. On n labels we have 2r(E) = n and 2r(X) > |X| for every nonempty
   proper X. Supply any two complementary bases.
2. Every order in the support satisfies

       W = max over cheap prefixes P of (2r(P) − |P|) ≤ n/d.

   We may even insist that the prior give positive mass to **every**
   order satisfying this promise. The masses can be very uneven.
3. No nonempty proper set is filled to rank by every supported answer.
   After any contraction every nonloop of the contraction wins on
   some supported order.

**Theorem.** Universal linear expected comparisons are equivalent to
the existence of some t > 0 such that for every such prior an adaptive
experiment can name q winners with e mistakes using c comparisons and

    E[q − 128e − tc] > 0.

One may abstain. There is no minimum payoff or number of reports, and
the player never has to recognise mistakes. Any fixed d works. A
linear exact solver proves necessity by reporting all winners.

The [earlier prefix reduction](../pivots/FLAT_PREFIX.md) pays a linear
preparation bill, affordable when looking for a linear batch. That
bill could swallow the entire payoff here. We will only run the
prefix search where we have the revenue to pay for it.

## Parameters and starting game

Suppose an ordinary [report game](REPORT_GAME.md) through size N
fails at price a with penalty 32 per mistake. We produce a failing
instance of the displayed game at price 2t through size 8dN.
Here 0 < t ≤ 1 is arbitrary and a can be any sufficiently small
positive constant depending only on t,d. Explicitly put

    u = 1/(16d),    k = u/128,
    2a ≤ kt,        a C_d ≤ u/130,

where C_d n comparisons always suffice to expose a grid of prefixes
with mesh at most n/(8d), or all prefixes if n < 8d. Use linear
selection recursively at medians to depth ceil(log₂(16d)), stopping
at singletons, so C_d = O(log(2d)). The excess changes by one per
label. Thus W > n/(4d) guarantees some grid prefix of surplus at
least n/(8d). Surplus means twice rank minus size.

First produce a strictly balanced losing prior with W ≤ n/(4d)
throughout its support, penalty 64 and price t. We divide according
to whether any positive-surplus winner-only game through size N
fails at these last parameters.

## Case 1. A positive-surplus game fails

Choose one of minimum size m, rank r. Contracting labels preserves
hardness whenever the result has positive surplus, since all winners
of a contraction lift. Thus 2r−m = 1 by trying a single contraction.
Also every nonempty set X has positive surplus, since otherwise
contracting X would leave positive surplus. A singleton cannot fail.

Use h = 4d independent copies of this prior. Build a matroid and
order together, placing appended labels later than all previous ones.

* Start with one copy. At each further copy take the direct sum
  with that copy and then append one free extension at the current
  full rank. This restores surplus one.
* Append one last free extension to reach surplus zero.

In a free extension the rank of X with z new labels is
min(r(X)+z, R), where R was the full rank. Equivalently take a
direct sum with free labels and truncate to R. All appended labels
lose in the prescribed order. Every nonempty subset has positive
surplus until the last extension, when only the full set can tie.
Indeed the direct sum adds surpluses and the truncation cap can
only cause a tie on a set of at least 2R labels.

Every prefix has surplus at most 1+m, including the prefixes inside
a copy. The final size is h(m+1) ≤ 8dN, as desired. Hardness is
preserved exactly. For each copy simulate the player with all other
copies drawn independently for free. Only comparisons internal to
the chosen copy need charging. Report just its guesses. Summing
the h nonpositive expected scores bounds the combined score from
above, since cross-copy comparisons cost money and guesses on the
extensions incur errors. Using independent orders matters here.

## Case 2. Every positive-surplus game wins

By the [strict game theorem](STRICT_GAME.md) there is a strictly
balanced winner-only obstruction at penalty 32 and price a on
n ≤ N labels. Call an order good if W ≤ n/(4d). We will show that
good orders have positive mass and that their conditional game
fails at penalty 64 and price t.

**A way to earn money on bad orders.** Run the grid search. If it
finds a prefix of surplus at least n/(8d), take its restriction.
All its winners lift. Run a profitable positive-surplus experiment
at the current conditional prior, contract its guesses even if wrong,
and continue at the new conditional prior while surplus is positive.
The process reports at least the initial surplus, since contracting
q guesses reduces surplus by at most q. Empty rounds can be handled
as in the ordinary game. Use deterministic profitable experiments
with questions constant on the support pruned. On an empty branch
the support strictly shrinks, and a nonempty report shrinks the
ground. All local winners still lift through the contractions.

At true prices, conditional expected revenue before the grid bill
is at least half the expected reports, since

    64 E e + t E c ≤ E q   implies   E[q − 32e − ac] ≥ E q/2.

This applies to each reached experiment. A prefix passing the test
therefore earns at least un in expectation. If none passes, abstain.
We only use the conditional guarantee given the grid transcript.
We do not condition a profitable strategy on the hidden event of
being bad. Instead, the observable test passes on every bad order.

**Switching rule.** At any node write g,b for the unnormalised
probability masses of good and bad orders reaching it. Include
all prior observations when choosing local strategies. If 64b ≥ g,
the grid strategy has unnormalised value at least

    n [ub − a C_d (g+b)] ≥ nub/2 ≥ kng.

In particular g cannot vanish at the root. Otherwise this would
already defeat the obstruction.

Consider any experiment designed just for the good conditional
law. Its future unnormalised payoff at any node is at most ng.
In the real game we can achieve at least k times that future
payoff. Induct up its decision tree.

* At 64b ≥ g use the switch above, irrespective of what the
  promised experiment wanted to do.
* Otherwise each comparison costs a(g+b) ≤ ktg. Combine the
  child strategies and subtract that fee.
* At an unswitched leaf with q reports and unnormalised mistakes
  e on good orders, reporting the same set gives at least

      gq − 32e − 31bq ≥ (gq − 64e)/2.

  We can also abstain, which suffices if the right side is negative.

At the root any positive conditional payoff would give a positive
real payoff. This proves the claim even for a single rare report.

## Restoring the support conditions

Let w be the maximum W in the resulting prior. We have 1 ≤ w ≤ n/(4d).
Mix in an arbitrarily small positive amount of the uniform law on
all orders of width at most n/d. A losing prior at penalty 64 and
price t remains losing for sufficiently small mixing at penalty 128
and price 2t. Indeed prune repeated comparisons. There are finitely
many deterministic trees. Every tree asking a root question or
making a nonempty constant report has strictly negative payoff at
the new terms before mixing, since doubling the charges subtracts
at least the original expected report count from twice the old
payoff, and a tree making no reports still pays for its first question.
The empty tree remains neutral. This argument gives no useful
minimum mass.

Moving any label to the front of an old order raises W by at most
one. Hence every nonloop after contraction can win. In particular
for positive contraction rank below full rank the union of possible
winners has size greater than twice the remaining rank by strictness
on the closure of the contracted set.

To break a proposed common tight set S, fix one old order. In its
outside subsequence take the shortest prefix V+y interacting with S,

    r(S ∪ V ∪ {y}) < r(S) + r(V ∪ {y}).

Such a prefix exists by strictness on S and its complement. Rank
adds between S and V and hence on all their respective subsets by
submodularity. Move V followed by y to the front, preserving the
remaining order. Greedy now fills V+y and therefore cannot fill S.

The new width is at most 2w+1. Before y in the old order, every
prefix had additive surplus across S and V, both contributions
nonnegative and therefore each at most w. The initial prefixes
inside V still satisfy that bound. Until the two orders have seen
the same labels again, the new prefixes consist of V, an old
prefix's S-part, and y. Their surplus is at most w+w+1. Thereafter
the prefixes coincide. Thus the new order occurs in the mixture.

## Scope

The general comparison problem remains open. The new task is finding
a profitable one-sided strategy on these promised priors. The price
loss is O(d log(2d)) for t ≤ 1. We use arbitrary matroids in the
positive-surplus case, so the minor-closed qualification of the
strict game does not automatically transfer.

[Lean](../../LinearMatroid/FlatGame.lean) proves the transfer by
induction over report trees, the local switching estimates, the
surplus and padding inequalities and the additive prefix bound.
The matroid constructions, conditioning, support extension and
composition with the earlier game theorem are written arguments.
