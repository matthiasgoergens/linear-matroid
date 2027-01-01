# Which price windows are worth searching?

The [two-basis window](../projections/CUT_WINDOW.md) uses two
sets of rank-sized cardinality to justify decisions outside a smaller
problem. Could choosing the two bases after seeing the prices help?
For that particular bound, **a single ordinary price interval already
competes with every choice**, including choices made in hindsight.
Local tests avoid this restriction. We give an algorithm that chooses
their prefix lengths and assigns their targets after one comparison batch.

Minimise on n labels of rank r with a public tie break. Let L ≥ 2
be a common integer [solver rate](../general/FUTURE_TREES.md) on
all minors, of order (1+log* n) log₂(2+2 log* n). Write
D = ⌈1+log₂ L⌉ and P = LD. Unweighted searches are free.

## The global test collapses to one interval

Write Fᵢ for the first i labels. For a radius w ≥ 0 let

    a = max(0,r−w),    b = min(n,r+w),
    h(w) = a − rank(Fₐ) + r − rank(F_b).

These are exactly the losers before the window and winners after
it. Contract the first a, delete everything after b and solve inside.
Lifting the result with the frozen predictions gives at most 2h(w)
wrong bits. Indeed, for analysis, freeze all correct decisions first.
Thereafter each wrong freeze fixes one bit and can change at most
one remaining bit by greedy persistence and rank. Apply
[mask repair](SAMPLE_POTENTIAL.md). The expected bound is

    O(n + min_w [Lw + P h(w)]).

We need no radius as advice. Evaluate zero and powers of two, including
the full radius n. Rounding up doubles width at most and cannot increase
h. Select the global cutoff and prepare the shells by working from
largest to smallest separately on either side. Median-based selection
uses linear comparisons in each remaining side, whose sizes decrease
geometrically after the first clipped cut.

Now allow arbitrarily many sets X of size r. A test with defect
d(X) = r − rank(X) may accept any x with its entire prefix through
x contained in X. It may reject y if all of X precedes y. Suppose
together the tests classify all but u labels, with maximum defect d.
The tests can depend on the entire unknown price order.

**Claim.** h(u) ≤ 2d, taking d = 0 for an empty family.
Only labels in the first r can be accepted. If r > u, some accepted
label has position at least r−u. Its test contains F_{r−u}, whose
nullity is therefore at most d. If r+u < n some rejected label has
position at most r+u+1. Its test lies inside F_{r+u}, so the rank
shortfall there is at most d. Missing sides contribute zero.

In particular take the two endpoints i,j of any two-basis bracket.
Then u = 2(j−i) and d ≤ dᵢ+dⱼ. The global algorithm attains the
earlier comparison bound even minimised over all partitions into
two bases, without learning any such partition. This compares
upper bounds. A particular smaller minor may of course have a
better solver than the common rate L.

## Local tests with overlapping rows

Prepare any collection of subsets Sᵢ, called rows. For each choose
the primal or the reversed dual, writing Rᵢ for rank in that
orientation. Order that row cheaply in its orientation. Preparation
costs extra. For the analysis take any of the following descriptions
after seeing the entire order.

1. Leave U undecided. Partition the other labels among target sets
   Yᵢ ⊆ Sᵢ, allowing empty sets. Predict each target loses in its
   row's orientation, hence wins in the original if the row is dual.
2. For each row take a prefix Aᵢ of length kᵢ disjoint from Yᵢ.
   Charge

       eᵢ = Rᵢ(Aᵢ ∪ Yᵢ) − Rᵢ(Aᵢ).

   Empty prefixes are allowed. A prefix can use labels assigned
   anywhere, including targets of other rows.

Define Q = Σ min(|Sᵢ|, D Rᵢ(Sᵢ)). With no description supplied,
one algorithm finds the exact optimum in expected

    O(n log₂(2+Q/n) + min [L (|U| + Σ kᵢ) + P Σ eᵢ])

comparisons. The minimum is over the descriptions above. The first
term is linear for linear total incidence, or even on dense rows
of total oriented rank O(n/D). The calculation also works on the
two smaller problems from splitting at any known price threshold,
using the dual of the cheap restriction and the expensive contraction
to hunt for errors on the two sides.

**Why the test works.** Every globally winning target in the chosen
orientation raises rank over Aᵢ together with the cheaper targets.
Those are all predecessors. Thus at most eᵢ predictions are wrong,
regardless of any guesses about the prefix labels. Once a description
is available solve the minor on U by freezing all predictions.
Lift and repair as before. This costs O(n + L|U| + P Σ eᵢ).

**Learning the description.** For each row put tᵢ = min(|Sᵢ|,
D Rᵢ(Sᵢ)). Ask for unordered prefixes of every power-of-two
length up to tᵢ, and of length tᵢ itself. Zero is free.
The combined quota is at most 3Q. Use [overlapping
selection](../batches/BATCH_SELECTION.md) once per polarity. Choose
the best available description by unweighted search, minimising
L|U| + P Σ eᵢ, with no further prefix charge.

Compare to any hindsight description. If kᵢ exceeds the cap, use
the empty prefix instead. The entire new defect costs at most
P Rᵢ(Sᵢ) = L tᵢ < L kᵢ. Otherwise round the prefix length up to
the next reported length. Move targets swallowed by the larger
prefix into U, at most kᵢ of them. The defect cannot increase
because the target set shrinks and the conditioning set grows.
These changes are simultaneous. No prefix must be emptied because
some other test reassigned its labels. This proves the bound.

More precisely the rounding cost for an in-cap row need only count
**its own targets** in the extra strip. A prefix shared by many
rows need not pay for every occurrence. This version can also use
arbitrary public caps and grids if the truncation and rounding
costs are charged explicitly.

## Separation and limit

Take d parallel classes of size L in rank d, and add one binary
column equal to the sum of one representative per class. This
connects all classes. Put the column last and order classes
consecutively. As d,L grow the global radius bill is Ω(Pd).
Indeed a radius below dL/4 reaches at most half the classes for
large d,L, leaving at least d/2 late winners. A larger radius
already costs Ω(dL²). Local rows consisting of the classes have
linear total incidence. Use each first member as a prefix, target
the rest, and leave the d first members and the extra column
undecided. All defects vanish and the comparison bound is O(n).
This separates the bills only. The classes themselves are easy.

Finding good local rows remains the hard part. In particular a
single fixed menu with linear Q cannot universally give vanishing
undecided mass and vanishing defects after rounding. Otherwise
its unordered selections would already predict all but o(n) bits
on every input, contradicting the [one-batch obstruction](../lower-bounds/SELECTION_BARRIER.md)
after adjusting size. The bound allows the rows to depend on an
earlier transcript.

[Lean](../../LinearMatroid/GuardWindows.lean) checks nullity
monotonicity, the global bracket arithmetic, the target bound
from the rank axioms and its stability under enlarging the
conditioning set and shrinking the target. The comparison algorithms
and their cost composition are written arguments.

[Joint guards](JOINT_GUARDS.md) allow multiple witnesses per target
and charge missing comparisons by their rank along a common scan.
