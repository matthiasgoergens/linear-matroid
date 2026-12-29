# A hidden cut through the actual dependencies

[A short adaptive sequence](../certificates/RANK_PILOT.md) of O(n/log n) set extrema costs expected linear comparisons and lets menu tests bound rank instead of counting competitors.

[The cocircuit test](COCIRCUIT_PROBE.md) proves coverage for adaptive requests with bounded circuit or cocircuit size, including overlapping set extrema.

[Probing both keys](PAIRED_PROBE.md) removes the median tests and allows the public partial order to change between scans.

[Public partial orders](POSET_CUT.md) let the solver reuse earlier comparisons and colour whole groups together.

For a single matroid let G be its minimum basis under a random strict
order Π on n labels, and L its complement. Write Π_S for the order
restricted to S. **There is an exact deterministic algorithm using**

    O(n + I(Π_G ; Π_L | G))

**expected comparisons.** The algorithm knows the prior. It learns G
itself. In particular, arbitrary dependence *inside* the winning order
and inside the losing order is free if the two orders are conditionally
independent given membership. Their interleaving can be arbitrary.

The proof handles many adaptive queries. Its main device is to freeze
a key's interval, for analysis only, the first time it excludes all
actual neighbours. Each later neighbour can then take responsibility
for keeping the two intervals apart. Two boundary tests per key suffice
if we know what to test. We charge for discovering those tests below.

## The more general statement

A deterministic client asks for greedy increments of normalised
submodular functions on the same labels, seeing only previous answers.
Take any finite conversation on each order. Let T specify all requests
and answers. Use binary entropy throughout. Structural computation,
including posterior computation, is free.

From T form a graph D. For each answer add i → j for distinct labels
when every tight set containing j contains i. A set is tight when
its answer increments sum to its function value. Every arc points
forward in Π, since greedy prefixes are tight. Tight sets are closed
under union and intersection by submodularity and feasibility of the
greedy vector (sum diminishing returns over a subset). Thus for this
request every predecessor-closed set is tight, being a union of the
smallest tight sets containing its elements. Every order respecting
D consequently reproduces all answers, by induction on requests.

We can use any graph determined by T with these order and sufficiency
properties. For one matroid use just the arcs from each basis member
to the outsiders it can exchange with. Each outsider is then spanned
by earlier basis members, as required. This gives the opening claim
since H(G) ≤ n.

Give each key at most two pointers in D, to its latest incoming
neighbour and earliest outgoing neighbour when present. Let C be
any hidden colouring with classes A,B, drawn conditionally on Π.
Require **each existing pointer** to cross with probability at least
1/h given Π, for h ≥ 1. Put J = I(Π_A ; Π_B | C). Then the whole
conversation takes

    O(h (n + H(T) + J))

expected comparisons. The algorithm uses h and the prior, and never
receives C. It is correct even off support. For one matroid colour
by G to get h = 1. Independent fair colours give h = 2. For independent
nonidentical keys they give J = 0, recovering [the product
theorem](ADAPTIVE_PRODUCT.md). For keys independent given a latent
variable Z they give J ≤ I(Π ; Z) by conditional independence and
data processing.

## A changing chain and frozen intervals

Maintain a sorted chain of points, initially empty. Each other key
has an open interval bounded by points or sentinels, initially the
whole line. An update changes one key only, shrinking its interval
or inserting it as a point. Other intervals retain their endpoints
even when a new point appears inside. The solver uses the
[two-key scan](INTERVAL_WITNESS.md) on the current request, ignoring
extra constraints. It either answers or names two keys such that,
even fixing all others at their actual positions, moving these two
within their intervals can change the answer.

In hindsight call a key safe when it is a point or its interval
contains no actual D-neighbour. Testing this definition only needs
its two pointers. Safety persists. Freeze the interval or singleton
at first safety. Initially safe keys are isolated. Otherwise only
the updated key can become safe.

When i becomes safe, give it up to two obligations.

* Raise its lower endpoint to at least the largest frozen upper
  endpoint of its previously safe incoming neighbours.
* Lower its upper endpoint to at most the smallest frozen lower
  endpoint of its previously safe outgoing neighbours.

Ignore empty families. A point counts as both its endpoints.
For an earlier safe predecessor j, its frozen upper endpoint lies
strictly below i. Indeed i was outside j's interval and could not
be its endpoint since i was not yet a point. The reverse holds for
successors. Thus the targets are genuine chain members and promotion
always fulfils both obligations. Each side can be discharged once.

A safe key with no pending obligation is ready. Moving **any set**
of ready keys preserves D. Against an unmoved neighbour this follows
from safety. Between two moved neighbours the later one respects
the earlier one's frozen interval, which contains its current one.
If boundaries touch, the later open interval excludes the boundary,
and a later point lies strictly on the correct side. So in a witness
pair at least one key is unsafe or owes a lower or upper test.

## Choosing an update without the record

At a public history choose the most probable of those six events
(two keys times three reasons). Its probability is at least 1/6.
All events are computable by enumerating possible true orders and
simulating the client and past intervals. They require no knowledge
of future probes. Break ties deterministically. On a zero-probability
history sort and finish.

**Pending side.** Take the weighted median of the target chain
members conditional on the chosen event. Compare the key with it
and tighten the tested endpoint or its opposite accordingly. The
median lies strictly inside the interval. Call the result satisfying
the tested inequality success.

For analysis send a record R consisting of T and for each key its
own update count at first safety, or a never flag. At every history
this determines the safety times so far, hence the frozen endpoints
and obligations. For any fixed δ > 0,

    H(R) ≤ H(T) + O_δ(n) + δ (M + V),

where M,V are the expected numbers of median and search updates.
Encode each count by a fixed-width remainder modulo ceil(1/δ)
and a unary quotient. Counts sum to at most the number of updates.

With unconditional probability at least 1/12 at this history the
pending target is at least as demanding as the median and forces
success. With probability at least 1/12 it is at most as demanding
and success discharges it. If failure has probability below 1/24,
the expected number discharged is at least 1/24. Otherwise the
test reveals at least log₂(24/23)/12 bits about R by averaging
relative entropy over the records forcing success. Summing over
the transcript gives M ≤ 48n + O(H(R)). Choose δ sufficiently
small and absorb to obtain M = O(n + H(T) + V).

**Unsafe.** Set m = ceil(12h) + 1 and d = 2^(−m). Consider the
posterior gap of this key among the chain points inside its interval.
Isolate each gap of mass above d as a heavy singleton. In each
remaining run pack consecutive gaps greedily up to mass d, including
zero-mass gaps. Neighbouring groups have combined mass above d,
so binary search among O(1/d) groups costs O(m) comparisons.
A heavy reply promotes the key in its known slot. A light reply
shrinks its interval to the outer boundaries of the group. This
strictly shrinks since the whole interval had mass one. Every
update therefore promotes or passes a new point, giving finite
depth even before expectation estimates.

At least V/6 searches in expectation start unsafe. At most n
turn safe. Each remaining such search is light and contains a
pointer strictly inside the new interval. Choose one independently
of C given Π. Let Z count in expectation those with the chosen
pointer crossing. Then

    V ≤ 6(n + h Z).

## Paying for a light reply

Use two private records U and W, each containing C, T, both pointer
tables and two tapes described below. U additionally contains Π_A
and W contains Π_B. These records are invisible to the algorithm.

Given T the pointers cost at most 4n bits. Give the multiplicities
of each target in unary with terminators separately for the two
directions. Any different assignment in the same allowed rows
would strictly worsen the sum of true positions for that direction,
yet equal multiplicities force the same sum.

Each tape gives, in promotion order, the number of labels of one
colour strictly below each promoted point. These counts are weakly
increasing in chain order. At insertion the neighbouring counts
give bounds with initial sentinels 0,n. If a span splits into
lengths a,b, send the nearer side and the smaller length using
O(1 + log₂(1 + min(a,b))) bits with a self-delimiting integer code.
The potential sum of log₂(1 + span) over gaps increases by at least
log₂(1 + min(a,b)) − 1 and never exceeds n. Thus both tapes cost
O(n) bits, even though the insertion order is adaptive. The decoder
knows the insertion slot from the public reply before reading the
next entry. Consequently

    I(U ; W) ≤ J + H(T) + O(n).

Expose each complete search reply as a single public message X,
and similarly expose median replies and client traffic. At a fixed
history, either private record can locate every key of its colour
relative to every current point using the tapes read so far.
Thus the record on the searched key's side determines X. The side
itself can be random, but C is in both records.

The expected decrease in conditional mutual information between
the records at this history equals

    H(X) − H(X | U) − H(X | W) + H(X | U,W).

For a probe this is I(X ; Y), where Y consists of C and the
record opposite the tested key. Indeed conditional on C one of
the two conditional entropies vanishes. Client traffic determined
by T also has nonnegative decrease.

From Y guess up to two light replies, one per opposite-colour
pointer. Locate that neighbour among the current points and guess
the group containing its gap. For a point use the gap immediately
before it. Discard guesses outside the search or heavy. A strictly
interior pointer always gives the right group, even for a point
since both adjacent gaps then belong to that group.

Under independent draws of X and Y at this history the probability
of guessing correctly is at most 2d. Under their joint law it is
at least the probability p of a counted crossing. Binary relative
entropy for the guess event gives I(X ; Y) ≥ (m − 1)p − 1.
Telescoping, with the one-bit loss only on searches, gives

    12h Z ≤ (m − 1) Z ≤ J + H(T) + O(n) + V.

Combining with V ≤ 6(n + h Z) gives V = O(n + H(T) + J).
Adding median probes proves the theorem.

## Why the choice of pairs matters

Take two copies of a k-label uniform matroid of rank k/2 in direct
sum, k even. Order the first copy by a uniform permutation σ, then
the second by the same σ. Given G the two half-permutations of σ
are independent. Thus the winner cut gives J = 0.

The [all-pairs condition](../entropy/ARROW_CUT.md) would require
splitting an expected s ≥ k/h corresponding names (write s for
the random count). Given C, both sides can read the same relative
order of these s names. Its conditional entropy is at least

    H(σ | C) − E log₂(k!/s!) ≥ E log₂(s!) − 2k,

since each relative order admits only k!/s! completions. For fixed
h this is Ω(k log k) by convexity. This separates the bounds even
allowing the colouring to depend on the input.

Conversely take k parallel pairs, permute the pairs uniformly
and keep each pair consecutive with an independent fair flip.
Given G both suborders encode the same pair permutation. The
winner cut pays log₂(k!) even though k comparisons suffice.
So this does not establish a universal linear bound. A useful
next step is to allow **different** cuts on different parts of
the interaction, paying only for information used by the probes.

[Lean](../../LinearMatroid/AdaptiveCut.lean) checks simultaneous
stability given the local inequalities, its witness consequence,
the nearest-neighbour inequality and the final budget arithmetic.
The construction of the intervals and the information argument
are written proofs.
