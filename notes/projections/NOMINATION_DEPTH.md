# Random representatives reveal a path of splits

[Overlapping groups](NOMINATION_DEADLINE.md) retain the logarithmic saving with an additive penalty for missed winners and allow local branching bounds.

Use [nomination rounds](NOMINATION_TAIL.md) with one change.
Independently pick a uniform representative for each distinct
nominee, freshly each round. The algorithm needs no representation.

Suppose every rank-two minor of the dual has at most q+1 parallel classes of
nonloops, q ≥ 2. This includes every matroid representable over
the field with q elements, in particular binary matroids for q = 2.
The condition holds on both sides of the two-copy algorithm if
the matroid excludes the uniform minor U(2,q+2) and its dual.

**Result.** For each side use any hidden fractional grouping
with zero uncovered mass. Write k_P for the number of repeats
among the original nominations inside group P. The expected
number of comparisons to finish both sides is

    O_q(n + Σ_P w_P k_P² / log(2+k_P)).

For comparison, arbitrary representatives gave a quadratic
charge per group. The proof below also gives a local progress
inequality when uncovered mass is positive.

## Fix all the other choices

Work in the current contraction with reference basis R.
Consider a class C nominating x. Fix one representative from
every other class and perform just those swaps to obtain R'.
For **every** i in C, R'−i+x is a basis, by the simultaneous
nomination argument applied to this choice. In particular x is
outside R' if C has at least two rows. We only need that case.

If i is picked, the next nominee of j in C−i is the first y with

    R' − {i,j} + {x,y} a basis.                                 (1)

Indeed the next round contracts all the new nominees including x,
and those contractions can equivalently be kept in the basis
test. Already contracted labels cannot satisfy (1). Labels omitted
because the opposite copy has certified them cannot be the first
answer, so use the whole order in the analysis.

For each y, (1) says that i and j have **different symbols**.
Moreover at most q symbols occur. For y in R' use the indicator
of the row y, since precisely pairs containing it pass. For x use
a constant. Otherwise take the dual with basis T complementary to
R' and contract T−{x,y}. This leaves rank two. Every i in C forms
a basis with y by the exchange of i for x. Hence these rows are
nonloops outside the parallel class of y. There are at most q
remaining classes, and by complementation two rows pass (1)
exactly when they belong to different classes.

Thus for any subset S of C we may form a tree by splitting S on
its first nonconstant column, then repeating within each child.
The row indicators ensure singleton leaves. If i in S is picked,
the distinct next nominees from S−i correspond **exactly** to
the branching nodes on its path. Each sibling subtree supplies
the column at that node, and these columns are strictly increasing.
The tree may depend on every other pivot. It is fixed before
drawing this one. No one has to build it.

## Two rounds of local progress

For a hidden group P let p be its current number of rows, v its
number of distinct nominees, d the number of representatives in
it and b = v−d. Use primes for the next round. Conditional on the
state before either round, for any positive integer h with
2 h q^(h−1) ≤ p,

    E[d + d' + h b + b'] ≥ h/2.                                (2)

If v ≥ h this follows from d+b = v. Otherwise take the largest
intersection S of the live rows of P with a single class C.
It has at least p/h rows. A pivot outside S costs one unit of b.
Conditional on landing inside S, it is uniform there. At most
q^(h−1) leaves have depth less than h, by the branching bound.
With probability at least half, v' ≥ h. This proves (2).
For h = 1 the same bound holds whenever p ≥ 1 by d+b ≥ 1.

By the [incidence bill](NOMINATION_TAIL.md#where-the-delays-go),
the weighted sums of b and b' are each at most the original
uncovered mass e on every trajectory. For instance if we count
only groups with p ≥ 2 h q^(h−1), twice the expected rank drop
over the two rounds plus 2(h+1)e bounds h times their total
weight. This works for a new grouping at each state, fixed
before drawing the pivots.

## Summing the cost

When e = 0 all positive-weight groups have b = 0 throughout.
In particular after one round p = k_P. Take disjoint pairs of
rounds thereafter. For p positive the largest allowed h (always
allowing 1) is Ω_q(log(2+p)), so the expected drop in p is at
least c_q log(2+p) by (2).

Set V(p) = p²/log(2+p), with natural logarithms. For 0 ≤ a ≤ p,

    V(p) − V(a) ≥ (p−a) p / log(2+p),

since u/log(2+u) is increasing. Thus the conditional expected
potential drop pays at least c_q p. The two rounds together
cost at most 2p in row counts for this group. Telescope to zero
and sum with weights. Each remaining row has total weight one.
The two residual ranks together are exactly the number of labels
still being compared, so shared minima give the stated result.
A finished copy can take empty rounds. The very first round
costs expected O(n).

This still allows a single group of linear size with almost
all nominations identical. Even binary tables can give balanced
trees where every pivot sees just logarithmically many distinct
second nominations. The theorem does not prove an improvement
over the general worst-case solver for arbitrary binary inputs.

## Checks

[Lean](../../LinearMatroid/NominationDepth.lean) proves the shallow
leaf bound and the arithmetic for (2) after clearing denominators.
The matroid reduction and potential argument above are on paper.
[Binary tests](../../scripts/check_nomination_depth.py) vary one
representative at a time on 1,789 nonsingleton classes, 1,621
with other swaps. They check pair symmetry, the two distinct
first differences on each triple and the binary leaf depth
identity on both the class and a subset.
