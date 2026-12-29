# Insert some labels and peel the rest

Suppose some labels can be inserted cheaply into a sorted list.
Other labels may take many comparisons to insert, and there may
be quadratically many [possible exchanges](../exchanges/SWAP_COMPONENTS.md)
between them. Can we exploit simple circuits on this second set
without knowing which labels belong to it?

**Yes.** Even the choice between circuits and dual circuits can
differ from label to label. The algorithm discovers enough of the
partition by interleaving two kinds of work.

## A bound for each input

Minimise with public tie breaking under a known comparison order P.
Only further weight comparisons count. At any ideal I contract I
and restrict to the labels available immediately after I. Call
circuits of this matroid simultaneous circuits. Use the dual matroid
and reversed order for the other direction.

Fix an arbitrary set G and write B for its complement. For x in B
define

    d(x) = min over the two directions
           max over simultaneous circuits T containing x of |T ∩ B|.

Use zero for an empty maximum. In particular we count only the
members of B, even when many elements of G are needed for T to
be a circuit. Test this in the original problem with all labels.

Run the [single sorted sample](SWING_COVER.md#a-single-sorted-sample).
Write p(x) for its hidden price, zero on anchors and settled labels.
One unit probe of a live nonanchor uses the current counter of x,
increases it by one, and tests the membership rules and then a
gap range of radius 2^j−1 at the updated counter j. On success
settle or insert x into the sorted chain. The cost including the
final binary search is O(1) amortised per probe. Each label takes
at most p(x) probes, even interleaved with other work, since the
chain only grows and the span used to define p counts ground labels.

**Theorem.** One Las Vegas algorithm costs in expectation

    O(n + E min_G (Σ_{x in G} p(x) + Σ_{x in B} d(x))).

The minimisation is after the sample. No set, prices, widths or
directions are supplied. The result holds on a single transcript
with no hypotheses on future minors.

In particular fix G before the coins, possibly using the actual
order. It suffices for expected linear comparisons that

* Σ over B of d(x) is O(n), and
* in the true order restricted to G, for dyadic t ≤ |G|, the sum
  of [switch sizes](../lower-bounds/SWING.md) over consecutive t-blocks
  is at most A |G| / (1+log₂ t)^(3+ε), with fixed A, ε > 0.

The [ground span estimate](SWING_COVER.md#why-the-hidden-prices-are-small)
bounds the price sum. In particular this includes the sparse exception
result there, since d(x) ≤ 1 + degree in the exchange graph on B.
The new criterion also permits dense exceptions.

## Algorithm after the sample

Keep all original labels. Recompute which labels are **live**, meaning
both outcomes are still possible. Retain every comparison. These
structural computations may use exhaustive search. Stop if none are
live. Let S be the sorted chain of anchors, including later insertions.

For each live x prepare two [mixed peeling](../boundaries/MIXED_PEEL.md)
tournaments, one in each direction. In the losing direction take any
inclusion-minimal feasible prefix before x that spans x. Use x and
the other maximal labels of that prefix with x appended. This set
is a simultaneous circuit, consists entirely of live labels, and
finding its maximum certifies that maximum as a loser. The reversed
dual tournament certifies its minimum as a winner. Both tournaments
exist, have size at least two and contain at most one anchor because
their labels are pairwise incomparable. Their simultaneous circuits
remain valid for the original P since we have only added comparisons.

Let h be the smallest prepared tournament size.

1. With probability 1/h execute a smallest tournament and keep
   its comparisons. This settles at least one live label.
2. Otherwise choose x uniformly among live nonanchors. With
   probability 1/2 probe x. With probability 1/4 each choose one
   of its two tournaments and probe a uniform member of that
   tournament. If that member is already sorted do nothing.

Recompute after each step. Tournament comparisons cost less than one
in conditional expectation per step. Probe costs are amortised over
the whole run. A step with no comparison can simply be repeated.

## Analysis

Fix the sample and G. At any state with m live labels at least m/2
are nonanchors. Indeed, for this argument alone contract the known
winners and delete the known losers. Every compatible answer restricts
to an optimum of this minor on the live labels. In the minor scan
the sorted live anchors with all other live labels contracted and
again with them deleted. By [diminishing returns](../entropy/CHAIN_SANDWICH.md#early-and-late)
the two winner sets sandwich all possible anchor winners and differ
by at most the number of live nonanchors. Every live anchor must lie
in the difference.

For each x in G keep its remaining probe allowance, initially p(x).
Use up one unit whenever x is probed. For the other part of the
potential put

    N_i = number of x in B with d(x) ≥ i,
    R(m) = m + Σ_{i=1}^n min(m, 4 N_i).

All N_i are fixed throughout the continuation. Initially R is at
most n + 4 Σ_B d(x). Both parts of the potential are nonincreasing.
Set k = floor(h/4).

**If k = 0 or 4 N_k ≥ m**, a tournament drops R by at least 1+k.
Indeed for every level from 1 to k the clipped term falls by at
least one. The 1/h chance of a tournament gives expected progress
at least 1/4. The retired vertex can have any width whatsoever.

**Otherwise** at least m/4 live nonanchors either belong to G or
belong to B with d(x) < k. Thus a uniform live nonanchor has this
property with probability at least 1/4. In G a direct probe pays.
In B at least one of its tournaments contains fewer than k elements
of B, regardless of the public choices of witnesses. It has size
at least h and at most one anchor. At least half its members are
therefore unsorted members of G. Conditional on the probe branch,
the probability of spending a G unit is at least (1/4)(1/4)(1/2).
The branch occurs with probability at least 1/2, giving expected
progress at least 1/64.

Summing conditional decreases up to any finite horizon bounds the
expected number of steps by 64 times the initial potential, hence
also gives almost sure termination. The comparison bill follows
by the same truncation for tournament costs and the probe accounting.
Taking the best G separately for each sample proves the theorem.

## An example with a clique of difficult labels

Take d ≥ 2, g = d² and r = floor(g/2). Start with a rank-r uniform
matroid on g core labels G and one extra port. Replace the port by
g parallel copies and subdivide each copy into a series pair. These
2g new labels are B. Equivalently a set with a core labels, b single
branches and c full branches has rank

    b + c + min(r, a + 1[c > 0]).

The first label of each branch contributes freely. Completing any
branch gives access to the common port. Public comparisons consist
of d disjoint chains of length d on G. Consider actual orders
concatenating the chains within G, with arbitrary interleaving of B.

* A t-block on G meets at most 2+t/d chains. A switch is an
  antichain, so the required sum is O(g/t + g/d), enough even for
  power decay with exponent 1/2.
* A circuit contains at most four branch labels. A branch represented
  only once contributes freely, and two full branches already form
  a circuit. A circuit after contraction lifts to a circuit by
  adding contracted labels, so d(x) ≤ 4 for every x in B.
* B is a clique since any two of its labels lie in a four-element
  circuit on two branches, usable before any core label. In fact
  any set taking one member per branch switches simultaneously.
  It wins at the start and loses after the core and its mates.
  For the sparse exception criterion, any proposed easy set missing
  only O(n) edges must contain all but O(√n) of B. At the largest dyadic
  scale there are at most two blocks. Their switch sizes sum
  to Ω(n), so the
  decay condition fails.
* The ordinary [mixed widths](../boundaries/MIXED_PEEL.md) on B
  are large in both directions. Contract r−d core elements in
  chain prefixes leaving one available on every chain. The d next
  core labels and one full branch form a simultaneous circuit.
  Dually contract all core labels in the dual. One member per
  branch is now a circuit of size g, by the complement rank formula.

Thus the two separate estimates can both be superlinear while the
combined one is linear. This is a separation of bounds. The example
also has elementary solutions using its representation.

## Checks and limits

[Lean](../../LinearMatroid/SwingPeel.lean) verifies the clipped potential,
the two cases, the fraction in a cheap tournament and the arithmetic
of the drift. It builds on [mixed tournament](../../LinearMatroid/MixedPeel.lean)
and [insertion](../../LinearMatroid/SwingCover.lean) lemmas. The random
scheduler, expectation argument and example are written proofs.
[Finite checks](../../scripts/check_swing_peel.py) evaluate the drift
for every hidden set at each visited small state and check the example's
rank identities. The scheduler checks use arbitrary sorted anchors
and test the two branches separately from the insertion implementation.

At the empty transcript of a balanced uniform matroid there is still
no useful partition for this criterion. The open task is to obtain
one after cheap comparisons, or to replace the two tournament searches
with a more general way to make progress.
