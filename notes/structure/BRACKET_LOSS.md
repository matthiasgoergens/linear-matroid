# Disjoint threshold failures force a two-basis minor

This sharpens the [threshold transfer observation on wild-labels](https://github.com/matthiasgoergens/linear-matroid/blob/2940ecb/TRANSFER.md).
We charge failures on both sides together. Moreover we can assign
each failure a distinct label that actually crosses the relevant
boundary in the offending direction. The failures and their assigned
labels form two bases of a common minor.

## The setting

Use the [interval certificates](../entropy/PRODUCT_EXACT.md#1-certifying-decisions-with-intervals).
There is a known sorted chain. Labels are points on it or lie in open
brackets between chain points or sentinels. Priorities are strict.
For a nonpoint x let A_x and B_x be its smallest and largest possible
predecessor sets, obtained by making it early and all others late,
or conversely. Let P_x contain all other labels truly at or below
its lower boundary, and Q_x all other labels strictly below its
upper boundary. Thus

    A_x ⊆ P_x ⊆ Q_x ⊆ B_x.

Call x free over S if adding it raises rank, and blocked otherwise.
The certificate leaves x undecided if free over A_x but blocked over
B_x. Its **true threshold** lies inside its bracket if free over P_x
but blocked over Q_x. Thus an undecided nonpoint whose threshold
is outside has one of two kinds of failure. Define its culprit list
D_x as follows.

* Below, x is blocked over P_x. Take D_x = P_x − A_x.
* Above, x is free over Q_x. Take D_x = B_x − Q_x.

Each member of D_x is a nonpoint with a bracket crossing the respective
boundary and is actually on the indicated side of it. The statements
use the whole bracket order, without extra order constraints. An
unweighted upper bound can replace D_x by all labels whose brackets
cross either boundary of x. With partition brackets no culprit exists.

Choose any set X of failed labels whose open brackets are pairwise
disjoint. Then every D_x avoids X. Write

    λ(W) = r(W) + r(E − W) − r(E).

**Cut bound.** For every J ⊆ X and every W disjoint from X
containing the union of D_x for x in J,

    |J| ≤ λ(W).                                               (1)

In particular W can include extra labels to minimise the right side.
Even many crossers need not consume much connectivity.

## One sweep pays both sides

Sweep through E − W from cheap to dear. In each chosen bracket
for J, reorder the noncrossing remainder locally to put x first for
a failure below, last for a failure above. This is possible since
the brackets are disjoint. Just before x the swept set S is

* P_x − W in the first case, contained in A_x, with S ∪ W
  containing P_x,
* Q_x − W in the second case, contained in Q_x, with S ∪ W
  containing B_x.

Either way x is free over S and blocked over S ∪ W. Therefore
r(S ∪ W) − r(S) drops by one at x. By submodularity it never
increases. Its total drop is λ(W), proving (1).

## A distinct culprit per failure, with a rank guarantee

For T ⊆ E − X define

    q(T) = min { λ(W) : T ⊆ W ⊆ E − X }.

This is a matroid rank function. It is monotone, integral and zero
on the empty set. Adding a label to a minimiser increases its
connectivity by at most one. Intersecting and uniting two minimisers
proves submodularity since λ is submodular. By (1) the union of the
lists indexed by any J has q-rank at least |J|.

For completeness, this condition gives independent representatives
by induction. A singleton list family needs a nonloop. If a proper
nonempty subfamily is tight, choose its independent representatives
recursively. They span its union. Contract them and use induction
on the remaining lists, whose inequalities follow by adjoining the
tight subfamily in the original inequalities. Otherwise choose a
nonloop in any one list and contract it. Every remaining nonempty
subfamily had at least one unit to spare. In both cases remove
contracted elements from remaining lists. The empty family is trivial.

This gives distinct y_x ∈ D_x with Y = {y_x} satisfying
q(Y) = |X| = k. In particular every cut separating X and Y has
connectivity at least k.

## Remove the other labels

Here is the needed special case of the matroid linking argument.
While e lies outside X ∪ Y, delete or contract it preserving the
cut lower bound. Loops and coloops can simply be deleted. Otherwise
write r for current total rank. If both choices fail, take a bad
Y-shore A after deletion and a bad Y-shore B after contraction.
Use complements A', B' in the ground set **without e**. Then

    r(A) + r(A') ≤ r+k−1,
    r(B+e) + r(B'+e) ≤ r+k.

Submodularity applied to A and B+e, and to A' and B'+e, bounds
the sum below by the rank sums of the two original cuts with
Y-shores A ∩ B and A ∪ B ∪ {e}. Each costs at least r+k, a
contradiction. At termination λ(Y) ≥ k and both sides have
size k, so both have rank k and the total rank is k. This proves
the two-basis assertion. The correspondence x ↦ y_x is a statement
about actual bracket crossings. We do not claim it is a matching
of individually exchangeable partners in the final minor.

## What the bound buys

If every minor consisting of two disjoint bases has rank at most
p, then the failed brackets can be stabbed by p points. Indeed
repeatedly pick the smallest right endpoint among remaining brackets,
place a point just to its left inside all remaining brackets whose
left endpoints are strictly earlier, and remove those hit. The
brackets justifying the choices are disjoint. In particular if at
most b brackets overlap at any point, the total number of undecided
nonpoints is at most

    number with true threshold inside + bp.

One can use a smaller p computed by enumerating disjoint brackets
and possible crossing representatives with the cut condition, without
knowing the weights inside brackets. The factor b matters. A single
wide label preceding a cell of many parallel copies can leave the
entire cell undecided even though all copies have their true threshold
below the cell. The wide label is a loop after contracting the copies,
which does not prevent this failure.

For prediction the situation is better. By [one-sided rounding](../prediction/PRODUCT_GRID.md#1-what-wed-like-to-know)
a false positive in the all-left basis must be a true loser with
threshold inside its bracket. Symmetrically a false negative in the
all-right basis must be a true winner with threshold inside. The
mean Hamming error of a fair choice of these two bases is therefore
at most the total number of nonpoints with threshold inside. Crossing
brackets incur no additional term for this prediction guarantee.

[Lean](../../LinearMatroid/BracketLoss.lean) checks how predecessor
inclusions give the witness, the simultaneous sweep and connectivity
bound, and the rank arithmetic for removing an element and terminating.
Translating brackets to the sweep, choosing independent representatives
and assembling the minor are written proofs.

## Sharpness and checks

The conclusion cannot require a [triangular paired minor](RECIPROCAL_WIDTH.md#exactly-which-minor-controls-the-worst-order).
Take U(k,2k) with k extra loops as chain separators. The k true
winners have whole-line brackets and precede all separators. Alternate
separators with the k losers, giving each loser its own open gap.
All k losers are free over their guaranteed predecessors, yet already
blocked below their gaps. This attains (1) with W the winners.
All minors are uniform up to loops, so a paired minor has size at
most one. In particular, the two-basis parameter in this note differs
from the paired parameter controlling median recursion.

[Direct enumeration](../../scripts/check_bracket_loss.py) checks all disjoint
failed subfamilies of 5,000 random small binary systems and two
explicit instances. It tests every separating cut and searches
for representatives and contractions by brute force. This run
included 66 subfamilies mixing lower and upper failures.
