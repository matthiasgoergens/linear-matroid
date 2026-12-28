# A sorted sample tests approximate bases at the cost of the radius

Let G be the greedy minimum basis in the true strict order. Measure
distance by **exchanges**, e(A,B) = |A−B|. Only comparisons cost
anything. Structural search can be exponential.

**Approximate menu theorem.** Given L ≥ 1 bases on n labels, integer
radius k ≥ 0 and 1 ≤ s ≤ n, we can deterministically retain every A
with e(A,G) ≤ k while reducing the surviving list to diameter at most

    32 (n/s) (k + ceil(log₂(2L)))

in O(n + s log(2s)) comparisons. All guarantees hold simultaneously
for every order consistent with the transcript. The survivor list may
be empty when there is no near centre.

Consequently **k + ln L = O(n/log(2n))** suffices to get any fixed
positive error fraction in linear comparisons when one centre is
within k. Take s a sufficiently large constant times n/log(2n) and
return any survivor, adding k to the diameter bound. Sort bounded
small instances outright. This removes the extra log(en/k) on the
radius in [list expansion](THRESHOLD_LIST.md) and the path restriction
of [moving centres](MOVING_MENU.md). Even a centre one exchange from
optimal can have an improving path travelling arbitrarily far.

The main idea is to divide the charge for a comparison. A linear
amount of **weight** on probes works for arbitrarily sparse sorted
samples. We do not settle whether the same holds for unit probes.

## Fixed comparison weights for two bases

Consider bases A,B at exchange distance d. We know the order of
m ≥ 1 labels Y = (y₁,…,yₘ) in A−B, cheapest first. Put X = B−A.

**Packing theorem.** Before seeing any further replies we can assign
nonnegative rational weights w(x,i) to comparisons of x in X with
yᵢ, with total at least m/2 and at most one per x. For every possible
completion of the order,

    Σ over x cheaper than yᵢ of w(x,i) ≤ e(A,G),
    Σ over x dearer than yᵢ of w(x,i) ≤ e(B,G).                 (1)

In particular it is safe to accumulate the weights of *any* subset
of established outcomes. A particular probe need not identify any
individual mistake.

Contract the common basis members and restrict to the symmetric
difference. Both distances can only decrease by
[local completion](LOCAL_LIST.md#the-best-completion-of-a-local-order).
Reuse A,B for the disjoint bases of the resulting rank d matroid M,
so now B = X. Write Z = A−Y.

A scenario u gives each x its slot uₓ in 0,…,m, the number of anchors
before it. Interleave X with Y accordingly, breaking slot ties by a
public order. Compute two sets on this same order.

* W(u) consists of winning X labels in M/Z. Put f(u) = |W(u)|.
* H(u) consists of losing X labels in M restricted to X ∪ Y.
  Put g(u) = |H(u)|.

These counts are independent of tie order since anchor predecessors
are fixed. Local completion applied separately to A and B bounds them
by the corresponding errors on any true order with slots u. An anchor
that wins after contracting Z also wins without Z. There are m−f(u)
such anchors, and g(u) anchors win without contraction. Hence

    f(u) + g(u) ≥ m.                                           (2)

## The two counting inequalities

For every other scenario v we have

    f(v) ≥ |{x in W(u) : vₓ ≤ uₓ}|,
    g(v) ≥ |{x in H(u) : vₓ ≥ uₓ}|.                           (3)

For the first inequality keep the indicated set C of winners and
all anchors winning in v. These labels are independent in M/Z.
Indeed scan just them in u order. Each x in C won even on the whole
u scan. For a kept anchor, every preceding member of C in this scan
also precedes it in v, where it won. So every retained label raises
rank. This gives |C| + m−f(v) ≤ m. Apply the same argument to the
dual of the restriction in reversed order for the second inequality.
There Y is again a basis. Also W(u) excludes slot m since the anchors
span, and H(u) excludes slot zero since X is independent.

## Pay for the probes by linear programming

Maximise the sum of w ≥ 0, imposing for every scenario v

    Σ over vₓ < i of w(x,i) ≤ f(v),
    Σ over vₓ ≥ i of w(x,i) ≤ g(v).

This is a finite rational programme using only known information.
The scenario putting x alone first and all other outsiders last
bounds the total on x by one using the first constraint.

Take any feasible dual prices αᵥ, βᵥ ≥ 0 on these two types of
constraint. For each probe they satisfy

    aₓ(i) + bₓ(i) ≥ 1,
    aₓ(i) = Σ over vₓ < i of αᵥ,    bₓ(i) = Σ over vₓ ≥ i of βᵥ.

**Construct a single scenario u from the dual.** For each x let
uₓ be the largest i with bₓ(i) ≥ 1/2, defaulting to zero.
If uₓ < m then aₓ(uₓ+1) ≥ 1/2. Thus each winner in W(u)
gets α-mass at least half on scenarios moving it weakly earlier.
Each loser in H(u) gets β-mass at least half moving it weakly later.
The endpoint exclusions above handle the missing thresholds.

Sum (3) against the prices, then apply (2).

    Σᵥ [αᵥ f(v) + βᵥ g(v)] ≥ (|W(u)| + |H(u)|)/2 ≥ m/2.

Finite LP duality proves the packing theorem. Compute a rational
optimum by enumeration if necessary. In particular this does not
compare numbers obtained by arithmetic on the hidden weights.

## Resolve many pair tests with one comparison

Set h = k + ceil(log₂(2L)). For each unordered pair of centres at
distance at least 32nh/s, fix a direction A,B. Choose one s-subset
meeting all the designated A−B sets in at least 16h labels each.
As in [chain conflicts](CHAIN_CONFLICTS.md#choosing-the-sample), a
uniform subset hits each in mean at least 32h, so the hypergeometric
lower tail is at most exp(−4h). Take a union bound and find such a
sample by unweighted search. Sort it once. If there are no designated
pairs we are done.

For each designated pair use its sampled A−B labels as anchors.
Give the pair one ticket of weight one. Charge probes **within that
pair** according to (1). Resolve any outcomes already known for free.
Kill a centre and its incident tickets as soon as any single pair
charges it more than k. Never sum charges across different pairs.
Every live pair still has unresolved probe mass at least 8h−2k ≥ 6h.

Let T be the current total ticket weight. Some label x has unresolved
probes of total weight at least 6hT/n, weighting each probe also by
its pair's ticket. Compare x with the weighted median requested anchor
across all those probes. The anchors lie on the same sorted sample.
Either reply resolves at least half this weighted mass. Previously
implied comparisons may always be answered for free.

If a pair resolves mass z on this x, multiply its ticket by 1−z/2.
Here z excludes the ticket multiplier and is at most one. Thus the
total ticket weight decreases by at least 3hT/(2n). For a live pair
the cumulative resolved mass is at most 2k. Since 1−z/2 ≥ 2^(−z)
on [0,1], its ticket is still at least 2^(−2k). Starting at most L²,
the total falls below this threshold within O(n(ln(2L)+k)/h) steps.
No designated pair then survives. All updates can use rational numbers.

## Consequence and scope

To get exact expected linear comparisons on arbitrary matroids it
would suffice, on every input, to prepare in expected O(n) comparisons
a menu meeting the displayed size and ordinary radius budgets with
a guaranteed near centre. Use the theorem for exchange error at most
n/24, then [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
with fresh predictions at every node. Constructing such menus remains
open. The theorem also does not settle the unweighted version of the
[probe packing question](PROBE_PACKING.md).

## Verification

[Lean](../../LinearMatroid/FractionalProbes.lean) proves the dual bound
for integer-scaled rational covers from the counting and endpoint
hypotheses. It also proves the rank arguments for the common-order
width and joint independence from the predecessor and count conditions.
The minor and dual instantiations, finite LP duality, sampling and
ticket iteration are written proofs.

[Exact check](../../scripts/check_fractional_probes.py) reduces 23,520
choices of bases and anchors on the 405 labelled six-element binary
rank-three matroids with two disjoint bases to 364 distinct rank-table
pairs. It checks (2), (3) and the endpoints on 812,392 ordered scenario
pairs, solves all 364 programmes in rational arithmetic and verifies
both feasible solutions and equality of their objectives. The minimum
optima observed for m = 1, 2, 3 were 1, 4/3 and 23/11 respectively.

[Bucket probes](BUCKET_PROBES.md) extend the argument to partially
ordered samples and identify the exchange patterns that can make
the resulting comparisons uninformative.
