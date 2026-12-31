# Count capacity increases instead of resource types

[Sampling private slots](../projections/SLOT_PILOT.md) allows one additional priced private job on every slot without charging these jobs in the neighbourhood height.

[Redistributing sampled demand](FACE_REPAIR.md) extends the capacity bound to bounded private blocks. For example, the repeated union can include a private matroid on every block.

Let N be **any** matroid. Select a cheapest maximum-size set that
can be partitioned into k independent sets of N. For example we can
pack k forests, with the individual forests determined for free
after the selection. Put H = 1 + log* n, L = ⌈H log₂(2H)⌉ and
P = L ⌈log₂(2L)⌉. For answer size r the expected comparison cost is

    O(n + (r/k) L 2^O(√log₂(2L))).

Thus k ≥ L^(1+η) suffices for linear comparisons for every fixed
η > 0. This improves the sufficient multiplicity in
[scaling unions](UNION_PILOT.md). All bounds are for exact answers
on each fixed order with free structural work and public tie breaks.

## A parameter of the presentation

Let f be any normalised monotone integer submodular function.
Select according to the matroid with constraints |I ∩ A| ≤ f(A)
for all A. Its rank on X is min over A ⊆ X of f(A) + |X − A|,
as in [layer demand](LAYER_DEMAND.md#why-sampling-works).
Let b be the maximum length of a sequence of labels increasing f
strictly at every insertion, starting at empty. For every integer
d ≥ 8 our expected comparison bound is

    O(n + b P d⁶ 4^⌈log_{d/4} L⌉).                           (1)

Taking d = 4 · 2^⌈√log₂(2L)⌉ gives the advertised factor on b.
For coverage by resource types, each step must introduce a fresh
type. There may be many more types than steps. For example if each
label can use all but at most t of the types, b ≤ t+1.

First restrict to a minimiser T in the rank formula at full input.
All outside labels are coloops by equality, and f(T) ≤ r.
For the k-fold union take f = k rank_N by the matroid union formula.
Every strict step inside T costs at least k, so b ≤ r/k there.
This trimming matters when N has large rank. More generally if
every positive marginal on T is at least k, the same bound holds.
A sum of arbitrary matroid ranks each multiplied by at least k
qualifies. The number of summands does not enter.

### Why the parameter survives repair

Restriction is immediate. For contraction by an independent C use

    g(A) = min over D ⊆ C of f(A ∪ D) − |D|.

This is normalised by independence, monotone and submodular by
intersection and union of minimisers. Its inequalities say exactly
that adding C gives an independent set. A dependent contraction
reduces to contracting a basis and deleting the rest. If g increases
at x over A, use the minimiser at A as a candidate after adding x.
Then f increases over A ∪ D and hence over A. Thus the **same
sequence** works upstairs. We keep the original bound b throughout.

## One sample, with the true layers hidden

At a node on v labels call its presentation f again. Let G be the true
greedy winners. Use the [tight layers](LAYER_DEMAND.md#why-sampling-works)
of this order, including the final tail. For a layer with preceding
tight union T and winners W write h(A) = f(T ∪ A) − f(T) on W.
Feasibility and tightness imply |A| ≤ h(A).

Sample labels independently with probability 1/q and give each
sampled label q copies, with the same f constraints on counts.
Write S for the sample. The layer argument bounds the expected
absolute count error relative to q copies of each sampled winner
by twice the expected sum of

    max over A ⊆ W of q |S ∩ A| − h(A).

In brief, delaying winners to their layers only hurts them.
Contracting all copies of preceding layers then bounds missed
copies by these deficits via the rank formula. Extra loser copies
are bounded by missed copies plus the shortfall in sampled demand
on winners through the last tight layer, which has mean zero.

Close A inside W by adjoining all labels of zero marginal for h.
This preserves h by diminishing returns. The closure K satisfies
|K| ≤ h(A). Let F consist of unions of one such closed set per
layer. The sum of deficits is at most

    Z = max over K in F of q |S ∩ K| − |K|.

F depends on the actual order but is fixed before sampling.

**Trace bound.** On any m winners there are at most Σ_{j≤b} binom(m,j)
distinct intersections with F. Indeed in each layer scan the
intersection in public order retaining each label increasing h.
The retained labels generate the same closure as the intersection,
since they have the same value and are a subset. Intersecting that
closure with the m test labels in this layer recovers the trace
exactly, since the original set was closed. Concatenate the retained
labels in layer order. All earlier retained labels lie in T, so
diminishing returns preserves every increase when we replace T by
just those labels. Hence at most b labels in total encode the trace.
Layer boundaries are fixed for decoding. There is no price for
describing the layers to the algorithm.

### Expected discrepancy

Assume b > 0. Replace |K| by q times the count in an independent
sample S' inside the maximum. This can only increase the expectation
by convexity. Conditional on the symmetric difference on G, of size
m, its signs are independent fair coins. For N distinct traces the
expected maximum signed sum is at most √(2m ln N). Indeed the
exponential moment for each sum is at most exp(mλ²/2) by the
power series for cosh, so use ln(N)/λ + mλ/2 and optimise.

Weighting the binomial sum by powers of b/(b+m) gives
ln N ≤ b(1 + ln(1+m/b)). Since E m ≤ 2v/q, Cauchy–Schwarz on
√m and √ln N followed by Jensen gives

    E Z ≤ 2 √(q v b (1 + ln(1+2v/(qb)))).

Use the [forced threshold](PILOT_THRESHOLD.md) at ⌈q/2⌉ copies.
Forcing each label into its own test multiplies expected count
error by q by independence, and each mistake costs at least q/2.
Thus expected mistakes are at most 4 E Z. For x = v/(qb) ≥ 1,
this is at most C v x^(−1/3) for an absolute C, since
1 + ln(1+2x) = O(x^(1/3)).

## Recursion

If b = 0 every label is a loop. Otherwise take

    q = max(1, min(P, floor(v / (b (Cd)⁶)))),

enlarging C to at least one. At q = 1 the pilot is exact. Otherwise
the expected number of mistakes is at most v/d². Solving the pilot
and testing thresholds costs expected O(v + vP/q) = O(v + b P d⁶)
by the singleton case of the threshold primitive, which only
requires an occurrence matroid. Use the [same repair square and
depth cutoff](PILOT_THRESHOLD.md#3-adjust-density-on-the-successive-minors).
Expected child volume is at most 4v/d. The final general solver
costs expected O(n) over the frontier, and summing over at most
four children per node proves (1).

## Where generality runs out

For f equal to ordinary matroid rank, b is the rank. In fact any
globally exact f on a direct sum of parallel pairs has b at least
the number of pairs. A dependent pair forces capacity one on that
pair by monotonicity and feasibility of both singletons. Choosing
one from each pair therefore gives unit gains throughout.
The optimum itself takes one comparison per pair. This illustrates
why the cost of **local** competition still needs separate treatment.

[Lean](../../LinearMatroid/PilotBreadth.lean) checks lifting gains
through an envelope, stitching sequences and extracting generators.
The discrepancy, matroid and running cost arguments are written
proofs. The [checker](../../scripts/check_pilot_breadth.py) enumerates
all samples and traces on small randomly generated truncated coverage
instances after independent contractions.
