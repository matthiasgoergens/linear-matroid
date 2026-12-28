# Separate the arrows, one pair at a time

[Hidden cuts](../batches/ADAPTIVE_CUT.md) only require separation of actual extremal neighbours and allow adaptive requests.

[Two passes](CUT_COVER.md) cover every separated exchange at once.
The cut may leave an unknown sparse graph of pairs unseparated.

[Replacement orders](PILOT_ORDERS.md) only need to preserve pilot
answers and the bracket tests on their exchange partners. This
can reduce the shared information from superlinear to linear
on the same input distribution.

**Theorem (written proof).** Let Π be any prior on strict orders of
an n-element matroid. Let C be a hidden red-blue colouring of the
labels, possibly drawn **after seeing the order**. Require for each
order in the support and each pair of distinct labels

    Pr[their colours differ | Π] ≥ 1/h.

Let A,B be the colour classes and put J = I(Π_A ; Π_B | C), the
mean mutual information between the two induced suborders at a
fixed colouring. Then a deterministic comparison tree, correct on
every order, finds the minimum basis in expected

    O(h (n + J))

comparisons under the prior. It can use the prior and h. It never
sees C. Unweighted computation is free. One can exempt **all pairs
already comparable** under a supplied partial order P, requiring
correctness on every extension. Thus a preliminary comparison phase
is allowed, applying the theorem at each of its leaves.

[Fair suborder cuts](SUBORDER_CUT.md) prove the special case of
independent fair colours. Here even a distribution supported on
O(log n) colourings can meet the separation condition. For example
use the columns of a binary code with n codewords and constant
relative distance. The proof needs no inequality relating joint
entropy to redundancy for such cuts.

The trick is to use **prediction**, where every false positive
points to one actual exchange partner. The arrow remains fixed
while we probe. The analogous partner in an endpoint completion
can change whenever we modify a bracket. We use one hidden cut
through the whole exact repair, including calls on overlapping
minor ground sets.

## 1. An arrow fixed before the searches

Work in one exact call on s labels. Reverse P on reversing the
priority order, and restrict it to the current labels. Use duality
as in [PREDICT](../repair/PREDICT.md) to make the rank at most s/2. Let G
be the true greedy basis in this orientation.

For each outsider x, take the basis members in its fundamental
circuit. All precede x. Omit those already comparable to x in P.
If any remain, let y(x) be the **latest** remaining member. This
definition uses only the true order and call input. In particular
it ignores new comparisons made inside the predictor.

The entire table of arrows costs at most 3s advice bits. Send G,
then the multiplicities of the answers in unary with terminators.
Given G the sets are known. The maxima are determined by their
multiplicities. Another feasible assignment with the same counts
has the same sum of true positions, yet any changed row would
strictly decrease that sum. This is [the extrema code](HALF_GROUPS.md#2-a-short-description-of-all-thresholds).

Suppose we place some labels at their true positions as points
and give the others open brackets with point or sentinel boundaries.
Round the latter down to just after their lower boundaries. Respect
P by propagating these lower bounds forward along P, using the
maximum over each label and all its P-predecessors. Keep points
fixed. In more detail, use a point itself as its initial bound,
and the left boundary for a nonpoint. For equal resulting bounds
put the point first and order remaining ties by a linear extension
of P. This preserves P since every predecessor's initial bound
is strictly before a point it precedes. Each nonpoint can still
be placed no later than its true position, by putting ties just
after their common bound before any later actual key. The rounded
order is known.

Compute its greedy basis. A new winner x must have passed some
member of its circuit, else it is still spanned. It cannot have
passed a protected member. Since all moves are earlier, y(x)
exists and its **true** position lies strictly in x's original
open bracket. A point cannot be a new winner. This strengthens
[one-sided rounding](../prediction/PRODUCT_GRID.md#1-what-wed-like-to-know)
to retain old comparisons. The number of false positives equals
the number of missed winners.

## 2. A single prediction

Use an integer m ≥ 1 to be chosen, d = 2^(−m) and k = 2048.
Start an empty sorted chain of anchors. At each history design
the following searches using the posterior given all public
information. For a nonanchor consider the gaps of the chain,
including exterior gaps. Each gap of marginal probability greater
than d is a heavy singleton. Within each remaining run greedily
pack consecutive gaps up to mass d. Cover even gaps of zero mass.
Adjacent groups have combined mass above d, so there are O(2^m)
groups. Binary search with anchors learns the report (group index)
in O(m) comparisons. A light report determines the open bracket
between the outer boundaries of the group. Anchors have constant
reports. Use arbitrary designs of this form on null histories.

At each step stop with probability 1/(s+1). Otherwise pick one
uniform label, obtain its report and **insert it whenever it hits
a heavy gap**. Recompute the posterior and repeat. These are
pilots. At the stop freeze the design and read all s reports.
In each gap with at most 4k heavy hits promote those hits to points
by sorting them there. Other heavy hits keep their gap as bracket.
Anchors are points. Apply Section 1, then use this prediction in
the three-child repair of PREDICT. There is no fallback test based
on the number of errors.

For any nonnegative scores a_i at a history, possibly depending on
the true order and cut, the stopping identity is

    E Σ_i a_i at the stop = E Σ_pilots a_sampled.

Indeed conditional on reaching a history, and even fixing the
order and cut, each particular pilot and stopping have identical
probabilities. Sum over histories. In particular there are s pilots
in expectation.

In a gap with more than 4k heavy hits at least half have k heavy
hits on either side. Sampling such a middle hit splits a gap with
at least k labels on each side. At most s/k such insertions occur
in the entire chain by [the gap budget](../../LinearMatroid/AnchorInformation.lean).
Apply the identity to middle hits. Expected unpromoted heavy hits
are at most 2s/k = s/1024. This estimate holds per input.

The other false positives are light hits whose bracket contains
y(x). Call every such containment a hit of the arrow, regardless
of the predicted decision. Since the algorithm ignores C, at
least a 1/h fraction of hits in expectation have opposite-coloured
endpoints. This remains true in adaptive calls conditional on the
full order and algorithm tape. Apply the stopping identity to
these separated light hits. It suffices to pay for them at pilots.

## 3. What the other side can predict

At public history maintain as potential the conditional mutual
information between two private variables. They initially contain
(C,Π_A) and (C,Π_B), respectively. The initial potential is

    I₀ = H(C) + J ≤ n + J.

In each predictor give **both** sides the arrow message. This
increases potential by at most 3s bits. Also let each side know
the ranks of the current anchors among that side's live labels,
counting strictly cheaper ones in this call's orientation. Discard
these ranks and the message at the end of prediction. All past
calls' public reports remain in the history.

For a chosen pilot x let X be its report. Given C it is a local
function of the side containing x, since the ranks locate x against
the anchors (anchor identities are public). On the event of a
separated light hit the other side can **guess X exactly**. It
knows y(x), and can find its gap or tell it is an anchor. For
an anchor take the gap just before it. If the true partner lies
strictly inside the bracket, this gap belongs to the reported
group. The guess uses no information about whether a hit occurs.

Let W contain C and the private data on the side opposite x.
Revealing X drops potential by I(X ; W), conditional on the public
history and chosen label. Indeed expand the common C first. Its
drop is I(X ; C), and at fixed C the local-function identity gives
the remaining term. The separated light hit event is a function
of X and W. Under the product of their conditional marginals its
probability is at most d, since for each W it specifies at most
one light reply. Binary relative entropy therefore gives

    m Pr[separated light hit] ≤ 1 + I(X ; W).

The public history never conditions the search design on C. This
is why the guess is tested against the **unconditional on colour**
report marginal even when the colours depend on the order.

### Other changes of potential

* For a new anchor insert its rank into each side's nondecreasing
  list. Given that side's old data, the new rank splits a known
  span a+b. Send the smaller part and a direction in
  O(1 + log₂(1+min(a,b))) bits. Appending private data increases
  mutual information by at most their respective conditional
  entropies. By (1+min(a,b))(1+a+b) ≤ 2(1+a)(1+b), the cost is
  bounded by a constant plus a constant times the increase in
  the sum of log₂(1+span) over gaps. With sentinels 0 and the
  side size this sum is at most s, and there are at most s
  insertions. Both sides together therefore cost O(s).
* At the stop reveal the batch of reports. Given C this is one
  local message from each side, so potential cannot increase.
  Promotion sorts use O(s) comparisons since k is absolute.
  Publicly revealing any binary answer increases conditional
  mutual information by at most one bit in expectation. This
  also pays for the two repair filters, of expected O(s) cost.
  Keep their internal answers in the public history. Child answers
  are determined by their transcripts. Independent coins cost
  nothing. Forgetting private coordinates cannot increase potential.

These charges have absolute constants independent of m. Pilot
search paths are functions of the report and design. We never
pay for their m comparisons as separate increases of potential.
One may first telescope through bounded transcript lengths.
All positive charges are integrable at bounded recursion depth,
and the nonnegative pilot drops pass to the limit.

## 4. Close the recursion without a local success assumption

Keep a global counter of the sizes of all calls started. If it
reaches n ⌈log₂(2n)⌉ after completing a prediction, abandon the
entire recursion and sort the **original** input once. Check this
before processing children. No subsequent call starts after the
cap is reached. Stop the potential accounting before this emergency
sort. Empty inputs return immediately.

Write V for expected total size of calls started, E for expected
total misses, B for expected unpromoted heavy hits and L for expected
light arrow hits (all colours). With an absolute integer K ≥ 1 the
preceding estimates give

    E ≤ B + L,     1024 B ≤ V,     m L ≤ h (I₀ + K V).

Use fresh repair coins after every prediction. The [three sizes](../repair/PREDICT.md#the-three-sizes)
are bounded conditional on the actual order and prediction. Even
if the recursion is interrupted, the sizes of children actually
started are bounded by the sum of all three hypothetical sizes
computed using true optima. Thus

    48 V ≤ 48 n + 37 V + 912 E.

Take m = 1024 h K, rounding h up first. Substitution gives
V ≤ 8n + I₀. We needed no per-call bound on conditional expected
error. The prediction and filter comparisons total O(m V) in
expectation. The emergency sort costs O(V) in expectation since
on each tape invoking it the accumulated volume already covers
its cost.

All answers are exact by repair or sorting. There are finitely
many orders and termination is almost sure on each. Fixing a
terminating tape with at most the prior mean proves the deterministic
tree bound. Posterior updates in that tree follow the original
algorithm, without conditioning on the choice of tape.

## Scope

One useful consequence is that a public list of O(n) problematic
pairs may always be exempted by comparing it first. Even if C
depends on the order, revealing the answers increases the expected
initial potential by at most the number of comparisons. Conditional
on the full order the separation probabilities stay the same.

A barrier to this route is that some priors redundantly encode a
great deal of information in any two large suborders. The theorem
does not imply a suitable cheap cut exists. The algorithm only
uses the pair condition on actual arrows of visited minors. That
leaves room to choose a cut using the matroid structure.

[Lean](../../LinearMatroid/ArrowCut.lean) proves the crossing implication
given the spanning support, the report guess and the volume arithmetic
in integer units. The linear advice argument, probability calculations
and comparison-tree construction are written proofs.

[The rounding check](../../scripts/check_arrow_cut.py) ran 15,000 random binary
instances with overlapping brackets, old partial orders and points.
All 10,032 new winners had the predicted report. In 153 of those
cases the last circuit member was protected, so the omission rule
actually changed the arrow. This tests the combinatorial step alone.

## A limitation even with order-dependent cuts

Here is a prior that defeats **every constant h** in the all-pairs
criterion. It also illustrates why large J need not mean difficulty.
Fix any sequence of matroids. Write l = log₂ n. Sample N =
⌈2^(n√l)⌉ independent uniform orders, and set t = ⌈4n/√l⌉ for
large n. With probability tending to one no two agree on the
suborder of any t labels. A union bound gives at most

    N² binom(n,t) / t! = o(1)

since log₂(t!) = (4+o(1))n√l. Meanwhile the mean cost over the
list of the [median algorithm](ORDER_ENTROPY.md) has expectation
O(n) by the uniform-order result. By Markov choose a list with
both properties and let Π be uniform on it.

For each order the expected product |A||B| is at least
n(n−1)/(2h). Unless both sides have at least t labels this product
is at most nt = o(n²). Hence with probability Ω(1/h) both sides
are large. At any such colouring either suborder determines the
whole input on this support, so their conditional mutual information
equals the conditional entropy of Π. The weighted contribution from
large colourings is at least

    Pr[both large] log₂ N − H(C).

Indeed the average deficit of the conditional entropies from
log₂ N over all colourings is I(Π ; C) ≤ H(C). Thus J is superlinear
for every fixed h, even though the median algorithm already has
linear expected cost. Any general cut approach needs some way to
ignore information immaterial to the actual comparisons.
