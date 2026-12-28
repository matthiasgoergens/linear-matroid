# Hidden interleavings survive true rank quotas

In the [hidden cube construction](HIDDEN_CUBE.md) the precedence
constraints were supplied externally. Here they come from the answer
to an actual [laminar relaxation](../heaps/LAMINAR_SCREEN.md) using the true
matroid ranks. This costs us the independence of the relaxed answer.
It preserves a **public partition into two bases**.

## What the observer knows

The input is a tree of sets on n labels. We give the rank of every
node in a hidden transversal matroid M. Optimise the laminar upper
quotas equal to these ranks. We also give the relaxed answer B,
the rank of B inside every node and two disjoint bases of M covering
the ground set. All of this is fixed before choosing M.

Call B's labels sources and the others targets. For any order P
giving the stated relaxed answer let X(M,P) count target winners
in M and b(M) be the largest such count. Thus b measures the worst
error in predicting the true basis by B.

**Theorem.** For each ε > 0 there are arbitrarily large such inputs
where any menu of at most c(ε) log log n distributions over consistent
orders admits a choice of M with

    b(M) ≥ n/20,      max over the menu of E_P X(M,P) ≤ ε b(M).

The observer may choose the menu entry after seeing M. Even the
nullity of B is o(n). The proof gives the same random-menu version
as before.

The distinction between the two bases and B is necessary. If B
were independent, it would span every tight node from within.
Every rejected label would then be spanned by cheaper sources and
b would be zero.

This rules out estimating worst error from a few random completions
using just the disclosed information. It leaves open choosing the
orders from the full unweighted matroid, or extracting information
from extra comparisons made while solving the relaxation.

## Layout and parameters

Use even h ≥ 2 and L spacings t = (2h)^i, 0 ≤ i < L. Put

    q = h/2,   K = 1 + h (2h)^(L−1),   H = 8LK,   W = q 2^H.

The public complete binary tree has height H. There are H ordinary
layers j = 0,…,H−1. Each layer has q sources per leaf and q targets
per leaf attached at its depth-j ancestor. Add the following labels
per leaf.

* Kq private sources and Kq targets at the leaf.
* Kq duplicate sources at the leaf and Kq targets at the root.

A node contains the labels attached anywhere in its subtree. Give
it quota (H+2K)q times its leaf count. The total size n is
2(H+2K)W. Every quota is tight at B, the set of all sources.
Consequently the orders yielding B are exactly those putting each
target after all sources below its attachment. Necessity follows
since the smallest tight node containing a rejection must be full
at rejection. Sufficiency follows by scanning, since a source always
fits and each target finds its own node full.

The first announced basis consists of all ordinary and private
sources plus the extra root targets. The second is its complement.
These descriptions never mention hidden choices.

## Spreading out the cube splits

Choose a uniform spacing t and a uniform phase modulo 2ht. In each
complete window [a,a+2ht) of this phase activate its second half.
Write an active layer uniquely as

    j = a + ht + l t + r,     0 ≤ l < h,   0 ≤ r < t.

Use the [cube slot construction](HIDDEN_CUBE.md#packing-the-cubes)
in this layer at split depths

    i = a + kt + r,            0 ≤ k < h.

Thus each vertex has q sources and q targets, each able to take
any of its h incident edges. The same random rooted tree automorphism
is applied to all layers. When using physical leaf names for targets,
attach them at the corresponding physical ancestor, so the public
layout stays unchanged. Reserve inactive layers for the next step.

For a node at depth d with N descendant leaves, the active layers
together have rank exceeding their source count there by exactly

    q N f(d),     f(a+u) = min(u, 2ht−u) for 0 ≤ u ≤ 2ht,

with f zero off the windows. To see this, a layer j < d contributes
only independent sources. For j ≥ d we have all labels at each
included vertex. Rank is the number of edges incident with these
vertices. Each split bit before depth d contributes N edges instead
of N/2, since flipping it leaves the subtree. The other bits each
contribute N/2. The excess is N/2 per earlier split.

Only a window containing d can contribute. In its first half each
of the u earlier depths is used as a split by h layers, one for
each l. In the second half each of the remaining 2ht−u layers
contributes all h bits. This proves the formula. Using the same
offset for every layer would put too much of the change at one node.

## Filling the exact rank gaps

All remaining labels use a disjoint family of slots. Each inactive
source and each extra private source has its own slot e. Its paired
target can take e or a shared slot v. We shall arrange that each
node sees exactly (K−f(d))qN distinct shared slots on the targets
in its subtree, with one surviving witness pair per slot at the root.

Maintain a list of slots per leaf while moving up the tree. The
lists in a subtree are jointly distinct at the time it is built.
At a leaf start with Kq fresh slots, each witnessed by a different
private pair there. At depth d the desired list length per leaf is
(K−f(d))q. It is always at least q.

* At a rising step going upwards, append q fresh slots to each
  leaf's list, using that leaf's q pairs at the inactive layer d
  as their witnesses.
* At an unchanged step, point the inactive targets at the first q
  slots of their respective lists.
* At a falling step, d is active. Remove the last q slots from
  each list, identifying them with the first q slots in the list
  of the corresponding leaf in the other child. Pair leaves by
  flipping bit d in physical addresses. Removed and retained slots
  are disjoint. Each child's old slots map injectively into the
  resulting union, so no rank already prescribed below changes.

Use the final identifications in every target's options. Every
surviving entry still has its own witness at its original leaf.
At the root there are Kq entries per leaf. Give each a distinct
extra root target with that shared slot as its sole option, and
give one duplicate source at the corresponding leaf just the
private slot e of its witness. This source and the original source
of e are parallel. Slot identities are hidden. The public label
counts and basis partition are unchanged.

**Rank check.** In the auxiliary part of any subtree, all private
slots of its targets already occur on sources there, including
the private slots of duplicates. All private slots can be filled
by original sources and all distinct shared slots by targets.
Thus if A is the number of active layers, the subtree rank in units
of qN is

    (A + f(d)) + (H−A + K) + (K−f(d)) = H+2K.

Sources alone have rank (H+K)qN. In particular the relaxed answer
has nullity KW, independent of t and phase.

**Basis check.** On the cube part each colour separately is a basis.
In the auxiliary part the first announced basis fills private slots
with original sources and shared slots with root targets. For the
other basis put the duplicate sources into the private slots of the
surviving witnesses, those witnesses' targets into the shared slots,
and every other paired target into its private slot.

**Score check.** Exactly one source per private slot wins. Indeed
the first source for e precedes the paired target and has a unique
slot unused by any earlier label. Any second source for e loses.
The auxiliary target count is therefore exactly KW in every legal
order, even though the inactive layers may contain far more targets.

## One order for all staggered cubes

In original addresses use the lexicographic window traversal from
[hidden cubes](HIDDEN_CUBE.md#packing-the-cubes), now comparing
the parity of **all first ht bits of each window** before comparing
its remaining address information. Each edge of every staggered
cube flips this parity. Its active target nodes lie wholly within
one parity class. Insert targets as soon as their sources have
arrived. In every cube the even-parity vertices finish before the
odd ones. The active part therefore attains b₀ = AW/2, the same
upper bound as before. Thus

    b = b₀ + KW,     b₀ ≥ HW/8 ≥ n/20.

## Why the phase averaging survives

Use the last source time below each node, now including all extra
sources. The [crossing charge](HIDDEN_CUBE.md#comparing-an-arbitrary-order-to-a-depth-first-order)
is unchanged because i+t ≤ j ≤ i+2ht for each assigned split.
For a fixed split index k, spacing t and physical depth i, each
offset r gives just one possible window start a=i−kt−r, hence
one phase. Each start now contributes h layers for that offset.
The t offsets cost at most ht layer-phase pairs in total, exactly
the former budget. Therefore the same second moment estimate holds
for the active score X₀ relative to b₀.

For a menu of size s the mean best ratio is bounded by

    binom(h,h/2)/2^h + √(32 s h²/L) + 8K/H.

The last summand is 1/L. Choose h large enough, then L large enough
and s a sufficiently small constant times L. For fixed h,
L = Θ(log log n). This proves the claim.

## How small can the nullity be?

For any rank-quota relaxation of height H with relaxed answer B of
nullity k, the worst target count satisfies

    b ≤ Σ_A [r(A) − r(A ∩ B)] ≤ (H+1) k,

summing over tight nodes with at least one assigned target. Indeed
all winning targets assigned to A still increase rank after keeping
only the sources in A and their earlier group mates. For the second
inequality fix a maximal independent subset I of B. Each summand
is at most |A ∩ (B − I)|. Each of the k omissions is charged only
at ancestors of its label. The sharper sum is computable without
weight comparisons. [Lean](../../LinearMatroid/QuotaCharge.lean) checks
the charge to omitted labels and the bounded-multiplicity summation.

For any **fixed** ε and menu size choose h,L sufficiently large
and keep them fixed. Now increase H arbitrarily above 8LK. All
bounds still hold, since there are still at least H/4 active layers
and the phase average only used an upper bound on full windows.
Here k=KW is Θ(n/H) and H is Θ(log n). Thus linear worst error
is possible at the smallest order of nullity allowed by the height
bound, even with the menu obstruction. Constants in this version
depend on the fixed ε and menu size.

## Scope of verification

[RankCube.lean](../../LinearMatroid/RankCube.lean) proves the two sums
giving the rank profile, the staggered depth inequalities, the local
slot injection and survival rules, and the final rank arithmetic.
[HiddenCube.lean](../../LinearMatroid/HiddenCube.lean) checks the earlier
crossing charge. The matroid construction, traversal and probability
arguments are written proofs. Run `python3 -B scripts/check_rank_cube.py`
for independent augmenting-path checks of full and source-only ranks at every node, both
announced bases and the common benchmark on five small instances.
The tests use the identity tree automorphism and reduced heights.
