# Ask what would have happened with a ticket

[The two-rate ceiling](REPLAY_LIMIT.md) sharpens the sufficient threshold
to any fixed error fraction below (5−√13)/8 and proves the limitation
of this accounting method.

[Mixed batches](../prediction/BATCH_SPILL.md) count which errors cancel
before the next minor and derive a rank inequality for hard priors.

**Theorem.** Suppose that on every n-label matroid and every strict
order we can predict an arbitrary membership mask with at most
**0.174 n** expected wrong bits in expected O(n) comparisons.
Then exact minimum basis optimisation takes expected O(n) comparisons
on every input. The predictor can be infeasible. We have no such
predictor for general matroids yet.

The previous [signed edit](SIGNED_SQUARE.md) required 0.1578 n.
It kept some coins hidden from the predictor because the last filter
used independence. Here the predictor sees the entire initial sample.
That means giving one label a ticket might change other labels'
decisions. We **recompute the affected decisions**, using one
hypothetical sample per label. Only three actual recursive requests
are needed per round.

## Set up the three requests

Use public tie breaks and free unweighted computation throughout.
Fix any current mask B. Call its members rows and the rest outsiders.
For a sample S, contract unsampled rows and delete unsampled outsiders.
Let J(S) be the sampled labels on which free greedy disagrees with B.
Let Dᵢ(S) test whether i is a surprise in S ∪ {i}. This ignores its own
sample bit. Inserting an outsider can only lower other outsider tests
and raise row tests. Releasing a row reverses these directions, by
the cheaper prefix test. A change of one sample bit changes at most
one other sampled decision by ordinary or reversed dual insertion.

Use the following rational constants.

    a = 257/1000,     b = 83/125,        t = 10537/83000,
    α = 37761/83000,  β = 921/257,       g = 407/257.

Each label independently has three raw coins, a pilot bit of rate a,
a promotion bit of rate (b−a)/(1−a) and a uniform ticket draw.
Equivalently use the finite joint distribution of the pilot bit,
the promotion and two nested ticket tests. Let S be the pilot mask.
Before drawing it, prepare a table of high flags indexed by S.
A flag ignores the label's own bit and has the same monotonicities
as D. Below we construct a table with small error against D(S).
**There is no recursive solve on S.**

* Add absent high labels with successful promotions to S to obtain F.
  The inclusion rate conditional on all other raw coins is i = b for
  high and i = a for low.
* Give each included label a ticket if its draw falls below t/i.
  Write T for the ticket set. Each label has ticket probability t
  even conditional on every other raw location.
* Request the mixed solve on F. For the first side request release
  all rows, keeping just the outsiders in J(F) ∪ T. For the second
  restore all outsiders, freeing just the rows in J(F) ∪ T.

Use the [first two filters before thinning](THINNED_SQUARE.md#one-round-with-three-exact-requests).
The combined volume P of all three paid requests satisfies

    P ≤ |F| + |D(F)| + |T − J(F)|.

The first side's losing rows and the second side's winning outsiders
are certified global mistakes. Let h count them. The other diagonal
Z consists of the first side's winning outsiders and second side's
losing free rows. The [rank inequality](THINNED_SQUARE.md#filtering-with-a-biased-sample)
gives |Z| ≤ h. Also J(F) ⊆ Z ⊆ J(F) ∪ T, by persistence of the
first surprises in their respective orientations.

## The counterfactual filter

For each label x, keep all raw locations except x fixed. If x has
a ticket, use the actual outcome. Otherwise redraw just its raw
location conditional on a ticket, keeping the same table. This is
well-defined since its own flag is fixed. Recompute *all* affected
flags, promotions, tickets and requests. Include x in V precisely
if it belongs to Z in this hypothetical run.

Every global mistake belongs to V. A true outsider winner wins on
the first side whenever present, by restriction. A true row loser
loses on the second whenever free, by contraction. Thus after fixing
h errors and every correct label outside V, the remaining problem
has m = |V| − h labels with exactly h fewer errors. The same holds
if we conservatively include extra labels in V.

For the ideal filter, conditional on all other raw locations and
the true order, write c for the probability x is ticketed and in Z.
Then its probability of survival is

    c + (1−t)c/t = c/t.

This couples the filter to the **actual ticketed diagonal**. Testing
x against the actual side after adding just x would not in general
simulate the changes to other tickets or to J(F).

## The comparison bill

Condition as above. Let u,v be the potential surprise bit Dₓ(F) when
the pilot bit of x is off and on. Its own promotion and ticket have
no effect on this test. Turning the pilot bit on can only remove
same-side competitors and add opposite-side labels to F off x.
Thus u ≤ v. Write

    w = (1−a)u + av,        y = (i−a)u + av.

These are the probabilities of a potential and a sampled surprise
respectively. In particular y ≥ iw. The probability of a ticket and
a sampled surprise together is ty/i. The expected contribution to
|Z| is y + c − ty/i, and to the paid upper bound it is i+w+t−ty/i.

Since α = βt, the contribution to E[P + α|V| − β|Z|] is at most

    i+w+t−ty/i + αc/t − β(y+c−ty/i)
      ≤ i+t + ((1+α−t)/i − β)y.

The coefficient of y is g on low labels and −g on high labels.
The high surprise count minus the low surprise count cannot fall
when adding only high labels with flags frozen. Each entering surprise
pays for at most one other changed bit. A nonsurprising insertion
changes none. Thus we may upper bound the bill by using the signed
count on S in place of that on F.

Let x count flags, d count potential surprises on S, and Q count
flagged potential surprises there. The signed count on S has mean
a E[2Q−d] by own-bit independence. Since ga = b−a we obtain

    E[P + α|V| − β|Z|] ≤ (a+t)n + (b−a) E[x+d−2Q].           (1)

The last count is exactly the number of wrong flags. No variance
penalty for hiding tickets remains. A simpler choice
(a,b,t,α,β) = (2/9,2/3,1/9,4/9,4) gives the same identity with
g = 2. Repeating the optimised rule on residuals motivates the
slightly less tidy rates above.

## Why the hypothetical solves cost linear comparisons

Fix a prior on orders. Use [decision replay](../sampling/TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
before S to obtain a training transcript H. Apply it to predicting
the free basis of the pilot minor. The [tuple count and bounded
differences argument](../sampling/MASK_REPLAY.md#a-short-description-and-a-packing-bound)
applies to these mixed masks. Each fixed mask specifies its minor,
so total wins per label determine the tuple by uniqueness of all
minima. One mask flip changes at most two free bits.

On sampled labels the predictor hypothesis costs at most 0.174 an
expected errors. Choose replay tolerance a/50000. Complementing
predictions on sampled rows converts decisions to surprises.
The posterior means qᵢ(S) = Pr[Dᵢ(S)=1 | H,S] ignore i's bit because
H precedes S. Hence majority decisions on **all** labels have at most
(0.174+1/50000)n expected errors. Conditional on H the posterior over
orders is independent of S, so each q has the required monotonicities.

Draw thresholds uniformly on an interval of length 1/100000 centred
at 1/2, independently of the pilot. Flag above threshold. This costs
at most n/100000 additional expected errors. Cap training at a large
constant times n comparisons, using all-low flags on overflow. By
Markov choose the cap to cost at most another n/50000 errors in
expectation. In particular expected errors are at most 0.1741 n.

For each location x count the flags that would change on toggling
its pilot bit. The sum of these counts has expectation at most

    100000 n/a.

Indeed a threshold crosses with probability at most 100000 times
the change in its posterior mean. Bound that change by the posterior
mean of the absolute change of the Boolean bit. For any fixed order
and x the expected number of changed tests is at most 1/a by the
[one-bit bound](../sampling/FILTER_CHANGES.md#why-so-few-bits-change).
Only one sampled test can change, and each change ignores the tested
label's own bit. The bound holds for any posterior independent of S.

Skip the hypothetical computation for x if more than 10¹¹ flags
would change, and keep x in V. The expected number skipped is at
most n/200000. The large constant is only for proving linearity.

For every other x, both F and T change in at most 1+10¹¹ positions
each. The change in J(F) has size at most twice the change in F
by toggling one label at a time. Thus each hypothetical side differs
from its actual side by a bounded number of edits.

Compute the hypothetical mixed answers together, starting from
the paid answer. Each elementary change is insertion or deletion
of a free outsider, or the corresponding reversed dual operation
for a row. Insertion uses a fundamental circuit maximum, accepting
immediately on rank increase. Deletion uses dual insertion. These
operations work also for dependent contractions. At each step across
at most n hypothetical runs, [batched set extrema](../../THEORY.md#verification-and-sampling)
cost expected O(n) comparisons on the common keys. Now the hypothetical
side masks are known. Repeat from the paid side answers in the same
way. There are only constantly many steps per run. The actual side
answers include all fixed labels, so updates use the original corner
matroids. No hypothetical request is charged recursively.

## Removing the prior and summing the recursion

For each fixed matroid and current B, use the finite minimax game
as in [feedback repair](FEEDBACK_SQUARE.md#finishing-on-every-order).
Take the payoff to be P + α|V| − β|Z| with the conservative filter,
using mathematical answers. Pure strategies include the capped
training tree and flag tables at its leaves. Tables are finite even
when the thresholds used to construct their mixture are continuous.
Use the same skip rule on every order. Consequently the comparison
bound for implementing any strategy holds on every order, regardless
of how many replays it skips. All strategies are correct. The
prior-average proof, minimax and rounding therefore give on every order

    E[P + α|V| − β|Z|] ≤ (a+t)n + (b−a)·0.1741 n + n/10000.

The last allowance covers skips and rounding. The game can use just
rational strategies by approximation and free search. Since |Z| ≤ h
and m = |V|−h, substitution gives

    E[P + αm] ≤ αn + (β−α) E h.                             (2)

Repeat with the inherited mask on residuals. For k original mistakes,
the sum of h is at most k. Telescoping through finite prefixes bounds
total expected request volume by αn + (β−α)k. The total expected
scanned volume is finite and linear too, since each round pays for F
which contains a rate-a pilot. Hence this loop terminates almost surely.

At the start of every requested solve use a fresh prediction. By the
hypothesis the expected volume of all its children is at most

    (α + (β−α)·0.174)n ≤ (1599/1600)n.

Generate the tree with mathematical answers first. Summing by
generation gives expected total size at most 1600n. Recursively
implementing those answers is exact and uses expected linear
comparisons. The argument gives no efficient total time bound.

## Checks

[Lean](../../LinearMatroid/TicketReplay.lean) checks both conditional
charges, the ticket redraw identity, signed aggregation, the cutoff
arithmetic and both numerical margins. The underlying one-bit
influence bound is in [FilterChanges](../../LinearMatroid/FilterChanges.lean).
The posterior training, batched simulation, probability assembly,
minimax and recursive algorithm above remain written proofs.

[Exact enumeration](../../scripts/check_counterfactual_tickets.py)
checks both sets of rates. Each has 124,416 weighted raw outcomes
and 663,552 conditional redraws on two four-label examples including
dependent predictions. In 66,156 redraws another ticket changes.
The check uses exact rank scans and checks (1) directly. It does
not simulate training or establish the predictor.
