# What can the first successful threshold tell us?

[Discounted records](RECORD_SCAN.md) remove the witness density condition by continuing after a hit.

The [class scan](CLASS_SCALE.md) chooses a representative of a
projected parallel class. Previously we guessed a colour a for each
class and allowed any positive test to give the answer. We can often
**learn the colour for free in the description budget** by using
which test succeeds first. This matters when there are Θ(n/log n)
classes and the colours grow without bound.

There is also a limit. On one sparse binary example a single scan
with a freely chosen priority order and one threshold per word
has optimal average success probability Θ(1/√h) at height h.
Requiring every positive to work had given O(1/h) on a different,
dense example. The distinction between those inputs matters.

## Learn one digit per pass

Use the notation and hypotheses of [the class scan](CLASS_SCALE.md#a-class-grows-through-the-winning-rows).
Each outsider y in a class has an unknown integer

    b(y) = colour of its cluster after contracting the winning rows cheaper than y.

One test b(y) ≤ t costs at most one comparison against a sorted row.
Let a = min b(y) and let L be its multiplicity. By containment the
cheapest label attains a. Knowing a lets one more scan find a valid
representative, even when the representative is expensive.

First suppose a is bounded by B−1. Draw one independent uniform
band in 0,…,B−1 per label and scan in increasing band order. Test
b(y) ≤ band(y), stopping separately in each class on its first hit.
No band below a can succeed. If any minimiser drew band a the first
hit therefore reveals a. The miss probability is at most exp(−L/B).
Every plan uses **the same** random order, however its classes differ.

We can remove the known bound and handle much lower multiplicities.
Fix an integer k ≥ 1. Encode a by the following lexicographically
increasing tuple of k+1 nonnegative digits.

* Take the least positive z with a < z^k. Send z−1.
* Send the k digits of a in base z, most significant first, with
  leading zeroes. For z = 1 these are all zero.

Every digit is at most (a+1)^(1/k). For each position use fresh
public bands with probability 1/((i+1)(i+2)) for band i ≥ 0.
The probabilities telescope. One can collapse the tail above the
largest relevant digit into a final dummy band. On visiting y,
test whether the corresponding prefix of the code of b(y) is at
most the already learned prefix followed by the current band.
This is an initial segment of the integers, hence a single threshold.
Record the first successful band for each class. Retire invalid
prefixes or missing digits on paths relying on these results.

If the previous digits are correct, no smaller band than the true
next digit can hit. With probability at least 1/(6(a+1)^(2/k))
each minimiser draws that digit. Thus the chance that any digit
is wrong is at most

    F(a,L) = min(1, (k+1) exp(−L/(6(a+1)^(2/k)))).

We need not detect an error. The learner may keep a failure marker
instead of retiring a class, and after training guess a subset of
classes and override their learned colours with literal colours.
This includes every missing or invalid result on the genuine path.
A final class scan uses the corrected colours. The usual validation
still protects against every wrong guess.

## Consequence for the release screen

In [the sample theorem](CLASS_SCALE.md#screening-plans) replace its
condition (2) by

    s + Σ over early winners j of F(aⱼ,Lⱼ) log₂(2+aⱼ) ≤ A m.      (1)

The same expected O(n) comparison and E[V*]/p − εn winner bounds
hold, with constants also depending on k. Here m = pn, s counts
early nonloop classes and V* uses (1). The alternative using direct
class guesses works with the same replacement.

Indeed fix the best eligible plan given the sample and actual
weights **before** drawing bands. Guess its early classes as before.
Each pass makes at most one positive transition per class per state.
Use the [simultaneous scan](ORDERED_RELEASE.md#branch-on-comparisons-we-did-not-make)
with the public band order and reset its weights between passes.
The learner branches on skipped questions, so the actual replies
occur on one path. On that path the expected total literal override
length is O(A m) by (1). The subset itself costs at most 2m bits
since there are at most 2m winning classes on nonoverflow samples.
By Markov a fixed O_(A,ε)(m) bit budget loses at most εm/4 expected
sample score, since even a complete miss costs at most 2m. Spend
the remaining tolerance on validation and the original transfer.
All path counts remain exp(O(m)). No independence across plans
or separate private scan orders are required.

In particular **any fixed positive power** L ≥ c(a+1)^δ suffices
to make the colour bill O(1) per class. Choose k > 2/δ.
The dense balanced example at the end of [class scale](CLASS_SCALE.md#a-limit-on-rules-accepting-any-positive-test)
has L ≥ 2^a and so is covered already by k = 1.

## A sparse obstacle for fixed priority

Consider a single class of all 2^h binary words, as in that example.
There are h winning bit rows in low-to-high order. Each outsider
is its word plus a common extra unit. Slot t is after t bit rows,
and the last basis row (the extra unit) is later than all outsiders.
A node of height t consists of words agreeing outside the low t bits.

A rule orders threshold tests in advance. Each asks whether a given
word is in slot at most some fixed t. The first yes determines an
arbitrary fixed output word for that test. Allow a default for no
yes. We even allow repeated tests, with R tests in total. This
includes adaptive choice on the all-no path. We do not permit the
rule to continue learning after a yes.

Generate a uniform downward path V_h,…,V_0 from the root, choosing
each child by a fair coin. At each visited V_b independently draw
a uniform word x_b in it before choosing the next child. Pick a
uniform stopping height a in 0,…,h. Give x_b slot b for b ≥ a,
using the smallest assigned slot on repeats. All unassigned words
get slot h. At each slot t all words already present agree on bits
above its low t bits. Their differences therefore cannot span the
next unit over the preceding units. All bit rows win, the cheapest
word has cluster V_a, and the required output is any word in V_a.
For a < h there is just one word at the minimum colour.

**Bound.** With H = h+1 the probability that any fixed rule works is
at most

    2(1 + √(2H R/2^h)) / H.                                    (2)

Couple all stopping heights by running down the same path. Initially
all words are at slot h. Remember the earliest firing test (or a
sentinel). As a decreases the remembered priority can only improve.
At node V_b before drawing x_b let p be the fraction of words in
that node that would strictly improve the record if given slot b.
An improvement has probability p.

Immediately after the draw, still in V_b and with the same cutoff b,
the expected competitive fraction is at most p−p²/2. Indeed a miss
leaves p intact. For a hit followed by another independent improving
draw, both words must have been competitive and their best eligible
priorities must strictly improve in that order. By symmetry this
has probability at most p²/2. On descent to a uniform child the
expected fraction is unchanged. Lowering the slot by one can add
only words with a test newly eligible at that slot. In expectation
this adds at most the number of such tests divided by 2^h since
the node is uniform at its level. This last estimate ignores record
priority, so dependence on the path is harmless. At the root the
initial competitive fraction is zero.

Telescoping gives Σ E p² ≤ 2R/2^h. The expected count of improvements
is Σ E p ≤ √(2H R/2^h). A fixed output pointer, starting at the
root or at any improvement, belongs to the next random child with
probability at most half, then the following descendant with
probability at most a quarter, and so on. Ignoring later replacements
only increases this lifetime bound. Thus the expected count of
successful heights is at most twice one plus twice the expected
number of improvements. Divide by H.

For one test per word this is tight up to constants. Assign each
word an independent uniform threshold in 0,…,h−1 and test in
increasing threshold order, outputting the tested word. For a ≤ h/2
put w = floor(√h/2), taking h large. With probability w/h the word
x_a has threshold in [a,a+w). Conditional on this, a different word
could win first only if some x_b for a < b < a+w has a threshold
in [b,a+w), using its earliest assigned slot. There are at most w
such distinct competitors, each with probability at most w/h.
Thus with probability at least 3/4 given the favourable draw, x_a
wins. Averaging over a proves Ω(1/√h).

Use independent classes sharing the bit rows, with separate extra
units. Differences within each class still vanish above the current
slot, so the construction is valid simultaneously. For d classes
and one fixed local rule per class, joint success is at most
(O(1/√h))^d with one test per word. Even choosing the best tuple
in hindsight therefore needs at least (d/2) log₂ h − O(d) bits to
cover all inputs. This limits local first-hit rules. It leaves
open communicating between classes, adaptive further passes,
tolerating rank loss and choosing other projections. In particular
it is no lower bound on general matroid optimisation.

[Lean](../../LinearMatroid/FirstHit.lean) checks the digit implication,
local second-moment arithmetic, telescoping and pointer recurrence.
The probability model, reduction and asymptotic estimates are written
arguments. [Checks](../../scripts/check_first_hit.py) enumerate coupled
paths through height four and exercise the digit scan with guaranteed
witnesses.
