# Cutting a Hall obstruction into two minors

[Two scans](HALL_PAIR.md) settle all two-target tests without the minimality reduction.

Fix the public order P, a first answer order A extending P with
constant greedy answer G, and a P-extension p giving H. All orders
are cheap first. A forbidden pair consists of y in S and x in X
such that y precedes x in A, x precedes y in p, and they can
exchange under P.

The [one-sided matching problem](ANSWER_ROWS.md) asks whether

    |S| + |X| ≤ r                                              (1)

whenever S ⊆ G−H, X ⊆ H and there is no forbidden pair. Indeed one
can take X to be all of H outside the neighbourhood of S.

Consider also the **disjoint version** allowing any S ⊆ G provided
S and X are disjoint. This is a stronger conjecture. The point of
the relaxation is that these tests pass directly to minors. We do
not assume it is equivalent to the original.

## A necessary condition on every initial segment

Take a smallest-ground-set failure of the disjoint version. The
following also holds for a smallest failure of the original version
among tests on which p respects A restricted to S. In particular it
holds for the original version restricted to antichain tests.

For every nonempty proper A-ideal I and every A-extension q starting
with I, some x in X outside I has its [dot](EXCHANGE_COVER.md) at a
winner y in I. In fact there are at least |S|+|X|−r such columns.
Thus each cut has a possible exchange crossing it, with x earlier
than y in p. If y is in S then x and y must be incomparable in A.

This is stronger than connectedness. Direct the A relations backwards
and add arcs y → x for possible dots of columns x in X over all first
orders. This directed graph must be strongly connected. Otherwise a
proper nonempty sink component is an A-ideal with no outgoing dot.

## Why the two smaller problems are legitimate

Write k = r(I) and use the induced comparisons on each side. An
order extending A on I can be followed by any A-extension on the
complement. Thus the first answers on the restriction and contraction
are fixed, respectively G ∩ I and G−I. It suffices that A forces
these answers. If we want the canonical answer order instead, it
is contained in the induced A, so no new forbidden pair is created.

Possible exchanges in either minor lift to P. The witnessing ideal
on the restriction is already a P-ideal. On the contraction adjoin I
to the witness. Both availability conditions persist and the four
ranks in the exchange square change by the same additive constant.

On the restriction use S ∩ I and X ∩ I. Every original p winner in I
still wins upon restriction, by diminishing returns. The disjoint
version immediately gives

    |S ∩ I| + |X ∩ I| ≤ k.                                   (2)

There is a subtlety for the original version. A target in I that
lost globally might now win. Move every such target to the column
side. This preserves the total and disjointness, and cannot create
a forbidden pair when p respects A on S. The remaining target set
still satisfies that order condition. Without the condition this
transfer needs a separate argument.

On the contraction use S−I and the members of X−I still winning
in the induced p order. Write H' for the contracted answer. A
global p loser cannot start winning after contraction, since all
of I is now in its prefix. Hence in either version

    |S−I| + |(X−I) ∩ H'| ≤ r−k.                              (3)

Adding (2) and (3) shows that at least the excess in (1) must be
lost from X−I. Each lost column x has its dot inside I. Indeed its
marginal over the strict p-prefix vanishes upon adjoining I, so
the first drop during the q scan is in I. Different columns give
different dots.

For an unrestricted smallest failure of the original question the
same conclusion applies at any cut where the restriction transfer
works. In particular no nontrivial A-ideal can have |H ∩ I| = k.
There would be no new restricted winners, and no external p winner
would be lost on contraction, since H ∩ I spans I.

## Consequences for a small search

Under the all-cuts hypothesis every A-maximal element belongs to X
by taking its complement as I. Every A-minimal element belongs to S:
if it were outside S, contracting it would preserve every target and
lose at most its rank from X. This last conclusion also holds in the
unrestricted original version. A unique minimum is impossible under
the all-cuts hypothesis, since it would precede its crossing partner
in A.

A failure with two targets must have them incomparable, by the
[nesting theorem](HALL_DELAY.md). Thus a smallest failure among
original tests with at most two targets has exactly those two labels
as the minima of A. Each has a crossing dot to a column incomparable
with it, hence strictly above the other minimum. These columns are
distinct. At rank five the [two-winner theorem](HALL_TWO.md) leaves
only two-target tests to check, since singleton tests always work.

## Formal scope

[HallCut.lean](../../LinearMatroid/HallCut.lean) lifts an exchange
square from a minor between two ideals, proves avoidance inheritance
and restriction of winners, verifies the target transfer and its
count, and derives a crossing dot from the two minor inequalities.
The minimal-counterexample argument, answer-order interpretation,
strong connectivity and search consequences are written arguments.
Neither unrestricted conjecture is decided by the reduction.
