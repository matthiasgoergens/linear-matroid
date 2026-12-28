# How many extra comparisons can fractional blocking need?

**Update.** [Combining local chains and shared deletion](../lower-bounds/LOCAL_BLOCKERS.md)
handles arbitrary short claims mixing internal sibling groups and leaves.

The [deletion argument](../lower-bounds/CONE_DELETION.md) requires a way to keep
overlap small. Can we simply drop that condition, perhaps after
a few extra comparisons? Even on binary matroids supplied as two
disjoint bases the answer is **no**.

For each integer t ≥ 2 we construct a linear comparison transcript
and a strict completion on n = Θ(t^t) labels. There are t equal
tiers of designated losers, Θ(n) in all. Each has t feasible
two-comparison win claims. Consider the [fractional blocking
LP](../lower-bounds/FRACTIONAL_CLAIMS.md) with fixed parameter k. Allow additional
comparisons between **any** labels, chosen adaptively. Even give
the algorithm the actual order for deciding which comparisons to
add. Only the comparisons added to the transcript and their logical
consequences count as known.

* For each constant 0 ≤ c < 1, after at most n^c comparisons a
  fraction at least 1−c−o(1) of the designated targets still have
  no fractional blocker. This applies even if we remove claims
  made infeasible and retest liveness.
* For the indicated claims this is sharp. With that budget we can
  give a single integral blocker per target on a fraction c−o(1).
  Blocking every designated target requires Θ(n) comparisons.

This is a bound on **enriching a transcript for a fixed family of
claims**. The same lower bound holds if all feasible short claims
are included. It does not apply to pruning the family, changing
polarity or directly optimising. On these examples every first-basis
label wins. The construction tests a proof method, not the conjecture.

## Two binary bases

Use words of length t over an alphabet of t letters including a
distinguished star. Put N = t^t. Give each word p a coordinate and
a unit column e_p. These form the main part of the first basis.
Call p special if it has exactly one star. For the second basis use

* another copy of e_p at every nonspecial word,
* at a special p with star in position j, a column x_p equal to the
  sum over F₂ of all t units on its axis line, varying just letter j.

Each line has precisely one special word, its own pivot. In a
dependence of second-basis columns the special coordinates first
kill all line coefficients, leaving only distinct units. Thus the
second list is also a basis. There are

    L = (t−1)^(t−1)

targets per position j, and tL/N tends to 1/e.

Add a marker z_w for each proper prefix w, including the empty word,
and a marker u_j for each position 1 through t. Each marker is a
fresh unit in its own coordinate, with a parallel mate. Put the
markers in the first basis and mates in the second. This adds
2((N−1)/(t−1)+t) labels. At full words write z_p for e_p itself.

## What is known

Give just these comparisons, with arrows from cheaper to dearer.

1. In the prefix tree point each z to all its children.
2. For each x_p in tier j point the marker of its length j−1 prefix
   to x_p.
3. Use the chain u_t < u_{t−1} < … < u_1. Point u_{j+1} to every
   target of tier j when j < t. Point u_1 to every second-basis
   column other than the targets, including all mates.

The number of edges is linear. For the actual order put all tree
labels first in increasing depth, then tier t, then u_t, then tier
t−1, then u_{t−1}, and so on through tier 1 and u_1. Put the other
second-basis columns last. Break ties within each group arbitrarily.
All targets lose since all main units precede them. The later
markers win in fresh coordinates.

## The t claims

At x_p in tier j, write v for its prefix of length j−1. For each
child w of v claim that **both z_w and u_j are dearer than x_p**.
There is one word q on the line of p beginning with w. Every column
other than x_p that is nonzero on coordinate q is above or equal to
one of these two markers.

* The unit e_q is in the subtree of w.
* A line column using a later axis than j and containing q has its
  prefix marker in that subtree. A line on the same axis containing
  q is x_p itself.
* Earlier axes and all second-basis copies of main units are above u_j.

So under the claim, no earlier column can supply coordinate q and
x_p wins. The claim is feasible since neither marker reaches x_p.
In the actual order u_j is dearer than x_p. A cheap key can therefore
hit the claim only by being in the upset of z_w. These upsets are
disjoint for distinct siblings. This illustrates why the second
marker is useful. It excludes the interference from earlier axes
without providing a cheap common blocker.

## Counting damage from arbitrary comparisons

Fix tier j. Each depth-j prefix w owns the region of all tree labels
in its subtree and all targets attached to those tree labels.
These regions are disjoint and forward closed under the original
arrows. Call w touched if its region contains the cheaper endpoint
of any new comparison. After m comparisons at most m regions of
this tier are touched. This counts the same comparisons afresh on
each tier and needs no assumption about which extra paths they create.

An untouched region is still forward closed. Its marker cannot
reach x_p attached to its parent, and u_j cannot reach x_p by the
actual order. Thus each untouched child still gives a feasible
claim. A cheap key can hit at most one such claim. With more than k
untouched children the required probabilities ≥ 1/k would sum to
more than one. This rules out even a fractional blocker. The target
is still live since it loses in the actual order and can win.

A parent whose targets can escape this argument must have at least
t−k touched children. There are (t−1)^(j−1) relevant parents and
(t−1)^(t−j) targets per parent. For t > k the fraction of tier j
that could have been repaired is therefore at most

    min(1, m / ((t−k)(t−1)^(j−1))).                            (1)

For m ≤ n^c and j ≥ ⌈ct⌉+2 the bound is O(1/t²), since
(t−1)^(j−1) ≥ t^(j−1)(1−1/t)^t. Summing over tiers proves the
claim. At j=t, repairing every target requires at least
(t−k)(t−1)^(t−1) comparisons. The argument is pointwise, so
randomising which comparisons to add under a hard budget cannot help.

Conversely for all j ≤ J find a maximum over all tree markers of
depths 1 through J together. It is cheap at every target and hits
all indicated claims in these tiers. For J = max(0,⌊ct⌋−1) this
uses at most n^c comparisons, recovering c−o(1) of the targets.
For J=t it costs O(n) and repairs all. The algorithm needs no
comparison of the maximum to a target for the existence of the
blocker. Its cheapness is a fact about this completion.

The matching upper bound for these families even holds for **every**
completion when counting unblocked losers among all designated
targets. Take a separate maximum of the children of each relevant
parent through tier J. This costs no more than the shared maximum
when J ≥ 1. For any loser in tier j ≤ J, either u_j is cheap and
hits all its claims or every child must be cheap by soundness.
Then its sibling maximum hits all of them. No marker sorting is
necessary. For J = 0 simply do nothing.

## Checks and implications

[TreeEscape.lean](../../LinearMatroid/TreeEscape.lean) verifies the
triangular binary kernel argument, private pivot and line separation
properties, confinement after extra comparisons, and fractional
obstruction for rational masses by double counting. The written
argument also works for real masses. The graph construction, tier
counts and asymptotics are mathematical proofs.
[The finite check](../../scripts/check_tree_escape.py) directly runs binary greedy
on both bases and checks every designated coordinate and claim for
t = 2,3,4. It checks confinement on sampled augmentations as well.

For a positive result it matters that we have a **linear** budget.
Sorting all the markers would exceed it, whereas one maximum suffices
on this completion. The sibling maxima also handle interleaving.
The broader question is whether shared extrema still suffice when
different targets at the same parent use different subsets of children
and pair them with different second markers.
