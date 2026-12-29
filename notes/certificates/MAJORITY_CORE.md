# Find a contraction whose possible winners have a majority

[The surplus game](../prediction/SURPLUS_GAME.md) needs only positive expected net gain on a different rank window and pays for projected mistakes.

[The third clock](THIRD_CLOCK.md) gives an additive majority margin
of exp(−d/2) per row of improving degree d. A binary tree construction
forces exponential loss for this margin in both orientations.

[Leave two improving exchanges per outsider](STAR_DELETION.md).
A linear-comparison search finds a reduction to two spanning forests
with expected deletion cost at most 3a+b+εn when removing a rows
and b outsiders would suffice.

[Extra contraction rank](../boundaries/SHIELD_MARGIN.md) measures exactly the
majority margin for series pairs and the longest known chain for
graphic pair requests.

[Nearly minimum covers](PIVOT_DESCENT.md) cost expected linear
comparisons for fixed accuracy. A reference basis whose improving
exchanges have maximum matching size bounded away from full rank
by a constant fraction now suffices for a majority step.

[Auxiliary matroids](../pivots/IDEAL_CORE.md) can guarantee a majority even
when no contraction works in either direction. For ordered buckets
the best margin equals the minimum overlap of two possible optima.

Here is a target for the arbitrary matroid problem. It asks for a
set of possible winners. We need not decide any of their identities
as actual winners, even in the contraction.

Orient the current problem to minimise with rank r ≤ n/2, using the
dual and reversed strict priorities if necessary. Fix an integer d ≥ 1.
Only consider instances with

    n < 4(2d+2)r.

**Sufficient condition.** In expected O(n) comparisons on every such
instance, give a set C to contract provisionally and a subset U of
the remaining labels containing every winner of M/C. Put w = r − r(C).
Require

    E[2w − |U|] ≥ r/d.

Then every matroid admits exact optimisation in expected O(n)
comparisons on every order. A local cost bounded by A n gives
O((1+A)d² n) overall. The containment must always be sound. The
margin alone is in expectation. An empty result (C = E, U empty)
is legal on unsuccessful trials. As usual unweighted computation
is free. This is an equivalence since an exact solver can take C
empty and U equal to the answer.

For example, with 100 projected winners even 190 candidates can be
useful, provided this kind of margin is available throughout the
recursion on a sufficiently large projection. The earlier
[nomination reduction](NOMINATION.md) pays for each surplus candidate
three times. Here it costs just one, with the proviso about orientation.

## What can we test without comparisons?

Given the transitive closure P of the transcript, let D(x) consist
of the certified cheaper labels. For any proposed C compute

    S(C) = {x : C ∪ D(x) spans x},      U = E − S(C).

This is the **smallest possible safe list** based on P. The greedy
test excludes S(C), including C itself. Conversely, for each x outside
S(C), put its strict predecessors first in any linear extension of
their induced order, then x, then the rest in a compatible order.
This is legal since the predecessors form a down-set and exhaust
the prerequisites of x. In the contraction x wins on that order.
Different x may require different orders. Exhaustive maximisation
over C therefore loses nothing for algorithms using comparisons only.

The best margin after learning P is exactly

    2r − n + max_C (|S(C)| − 2r(C)).

At rank n/2 the goal becomes particularly clean. Find a seed set
that, with the help of the comparisons, spans **more than twice its
rank** in this label-dependent sense, by a linear amount.
[Context-dependent suspension](CONTEXT_SUSPEND.md) used the same
closure to bound the mistakes in guessing all of S(C) as losers.
Here the maximum possible fraction of mistakes may approach one half.
We never make that guess.

### A positive margin with no decisions at all

In the uniform matroid of rank three on six labels, suppose the
transcript has just

    a < x,    b < x,    b < y,    c < y.

Every label can win and every label can lose. Each has at most
two predecessors and at most two successors, so it can occur in
the first three or in the last three. This transcript is attainable
by comparing the two specified pairs against each of x and y.

Call the sixth label z. Contract C = {z} provisionally. Now x and y
each have two certified predecessors in a rank-two problem. Thus
S(C) = {z,x,y} and U = {a,b,c}. Any two of these three can be the
projected winners. No individual answer is known even among the
candidates, yet the margin is one. Direct sums give a linear margin
with zero global decisions, on matroids supplied as two bases.
Without comparisons any such matroid has |S(C)| ≤ 2r(C) for every
C, since the ordinary closure meets each basis in at most r(C) labels.

## Pay for the corank of the list

At each node use the potential

    Φ = n + 2d min(rank, corank).

First solve (M/C)|U recursively. Its rank is w since it contains
the full projected optimum. Its greedy answer is the projected
answer, since restriction preserves winners and the ranks agree.
Every one of these w winners also wins globally by diminishing
returns. Contract **only those winners** in the original problem
and solve the remaining minor. All other labels, even members of
the provisional C and the losing candidates of U, can still be
needed. Undo the initial dualisation on return.

Write h = |U| − w. The first child costs at most w+h+2dh in
potential by corank. The second costs at most n−w+2d(r−w) by rank.
So the saving is at least

    2d(w−h) − h.

In expectation this is at least r, since E h ≤ E w ≤ r. In fact
one may work in the opposite orientation too, subtracting the rank
imbalance n−2r from that orientation's margin w−h before testing it.
The second child rank bound then starts from n−r, costing just
2d(n−2r) extra. For this mixed version ensure E h ≤ r, for example
by discarding all nonpositive adjusted margins. Indeed in the opposite
orientation h ≤ w−(n−2r) ≤ r on retained runs.

For n ≥ 4(2d+2)r solve a fair restriction, then solve its
[Karger survivors](../sampling/SAMPLE_CUT.md). Their expected sizes are n/2
and at most 2r respectively, each rank at most r. Thus the expected
saving is at least n/2 − (2d+2)r ≥ n/4. Zero rank is free.

In both cases the expected saving is at least n/(4(2d+2)).
Define children by their mathematical answers before executing them.
The potential over a generation drops in expectation by at least the
sum of parent sizes divided by 4(2d+2). Telescope to any finite depth.
Since initial potential is at most (1+d)n, the expected sum of sizes
is O(d² n). The nonempty tree is finite almost surely and induction
then proves exactness. A child may equal its parent. Fresh random
coins are used at each node.

## Application to finding rows

Use the smaller orientation. Suppose a basis can be chosen in
expected A n comparisons so that g rows have at most k cheaper
exchange partners, with E g ≥ δr. This assumption is only needed
in the rank range above. Apply [two choices](SECOND_CHOICE.md)
for rounds 0 through q = ⌊k/2⌋. At round i the optimum after
suspending hᵢ outsiders and projecting onto the selected rows has
size wᵢ and is known. Restoring the suspended labels cannot rescue
old rejections. Hence the known winners plus the suspension are a
valid list. With z = max(0,maxᵢ(wᵢ−hᵢ)) the earlier proof now gives

    h₀ = 0,    hᵢ₊₁ ≤ hᵢ + 2wᵢ ≤ 3hᵢ + 2z,
    hᵢ + z ≤ 3ⁱ z,    g ≤ 2w_q ≤ 2 · 3^q z.

Choose d = ⌈2 · 3^q / δ⌉. The resulting expected comparison cost
is O((1+A+k) 9^q n/δ²). The choice of orientation matters here.
This calculation does not replace the estimates on a particular
[record prior](../entropy/DECISION_PRICE.md) with a different potential.

## Scope

[Lean](../../LinearMatroid/MajorityCore.lean) proves the projected answer
and lifting implication, the predecessor exclusion, score identity
and the two potential inequalities in the smaller orientation.
The simultaneous algorithm, converse order construction, mixed
orientation and probabilistic summation are written proofs.
The missing step is to produce the comparisons giving a positive
linear margin for all matroids.
