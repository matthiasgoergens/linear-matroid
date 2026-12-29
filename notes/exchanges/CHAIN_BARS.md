# Repair through several sorted chains on just one side

[Crossing rectangles](CROSSING_PAIRS.md) show that k exceptions can
destroy far more than k disagreement pairs even when both surviving
graphs are perfect matchings. How much structure must the comparisons
outside those matchings have?

**Theorem.** Suppose the surviving reversed graph at G is a matching.
At the other basis H, suppose the nonreversing exchanges between
different surviving H components are witnessed through w sorted chains,
w ≥ 1. Then at most **(12w−3)k** disagreement pairs are lost.
There is no chain requirement at G. The H components can have
arbitrary size. The two orders can alternate between winners and
losers arbitrarily often.

The [single-line theorem](THIRD_SPLIT.md) has a better constant and
allows arbitrary components on both sides when **both** directions
have certificates on the same line. Neither statement requires the
algorithm to know the bases. These are tests for how well a comparison
transcript localises disagreements between its possible completions.

## What constitutes a witness?

Use the [pair reduction](PAIR_BUDGET.md#isolate-the-pairs). For two
strict orders P,Q, contract common winners and delete common losers,
leaving complementary greedy bases G,H of size d. Remove k vertices
from both reversed graphs. Keep the surviving G pairs xᵢ,yᵢ with
xᵢ in G and yᵢ in H. Put aside t ≤ k labels per shore, leaving
d−t pairs. Write columns for the surviving H components. We may
keep the old column names when putting further labels aside.

Embed each label z as (P(z),Q(z)). A witness for an H exchange
yᵢ → xⱼ across columns is any point strictly between those labels
in **both** coordinates. These exchanges point forward in both
orders. A chain of witnesses is strictly increasing on both axes.
One point may witness many exchanges. For example, if the transcript
proves yᵢ < a < xⱼ through a member of a sorted sample, use the
position of a in both orders. All witnesses from one such sample
form a chain. Different samples need no known relative order.

Only H exchanges on the retained pairs need witnesses. If removing
z more pair indices suffices for the witness condition, simply add
z to the loss bound. Leave these indices in the underlying minors
and omit them from the tests below.

## From matroids to rectangles

A pair is bad when its endpoints have different columns. Every other
pair is already a usable inversion. Give columns independent fair
colours and retain bad indices with red y and blue x. Some choice
retains at least a quarter of the bad indices. Every H exchange
between these selected shores goes across columns.

For each selected index draw the closed rectangle

    [lᵢ,rᵢ] × [bᵢ,tᵢ] = [P(xᵢ),P(yᵢ)] × [Q(yᵢ),Q(xᵢ)].

The [triangular test](TRIANGULAR_TEST.md#only-backwards-arcs-matter)
supplies a digraph in which every acyclic induced subset has size
at most t. To recall the argument, fix the discarded labels first
according to G, then separately according to H, and use the common
basis Y of retained y labels in both minors. In the first minor
the diagonal exchanges are present and the other supports go along
paths of the original off-diagonal G exchanges. In the second the
bad diagonal is absent. A triangular list of these differences
spends one unit per index of the excess rank of the restriction
over |Y|, at most t. Unselected members of Y are scanned first.

The only arcs i → j we must respect therefore have one of two forms.

* **Vertical.** tᵢ < bⱼ, from the paths in the first minor.
* **Witnessed.** rᵢ < a < lⱼ and bᵢ < c < tⱼ for a witness (a,c)
  on one of the w chains, from the second minor.

We prove that **3w−1 colours** suffice to make each induced graph
acyclic. Hence at most 4(3w−1)t indices are bad. Adding back the t
discarded pairs proves the theorem. In particular the general
logarithmic bound can be replaced by the smaller of the two bounds.

## Straightening the gaps

Extend the w chains to graphs of strictly increasing homeomorphisms
of the real line by linear interpolation and unit-slope tails.
Sort their heights pointwise. Each resulting graph is still continuous,
strictly increasing and onto. Add tiny distinct increasing vertical
offsets to these sorted graphs so they are strictly ordered everywhere.
At each witness abscissa one of the new heights still works, by the
strict inequalities and finiteness. Call the new graphs walls.

Between two consecutive walls L < U we can change horizontal and
vertical coordinates independently so the walls become y=x and
y=x+2. Indeed g = L⁻¹ ∘ U is an increasing homeomorphism with g(x)>x.
Map one interval [z,g(z)] increasingly onto [0,2] and extend by

    f(gⁿ(x)) = f(x) + 2n    for integer n.

The iterates run to both infinities since a finite limit would be
a fixed point. Endpoints agree. Use f on the horizontal axis and
f ∘ L⁻¹ on the vertical axis. This change is local to the gap.
It preserves rectangles, order and all witness inequalities.
In particular **no witness is strictly between these walls**.

## Colouring and ordering

Give each rectangle a key inside its vertical interval, measured
in the original vertical coordinates. Vertical arcs always increase
the key. It remains to check witnessed arcs inside each colour.

1. Give each wall one colour for rectangles it meets. Choose any
   intersected wall and any point of intersection. Its height is
   the key. Horizontal separation forces increasing keys on that wall.
2. Each remaining rectangle lies entirely in one gap or outside all
   walls. In each bounded gap use a new colour for rectangles meeting
   the middle line y=x+1 in straightened coordinates. Use the same
   intersection rule. This costs another w−1 colours.
3. Give each wall one further colour, shared by rectangles immediately
   above it in the lower half of the next gap and immediately below
   it in the upper half of the preceding gap. Include the unbounded
   outside regions next to the extreme walls. Use the **bottom** as
   key above the wall and the **top** below it.

For step 3 consider a witnessed arc i → j. Going from above the
wall to below it, the required inequality bᵢ < tⱼ is given. Going
from below to above, horizontal separation and the increasing wall
give tᵢ < bⱼ. On the same side in a bounded gap use straightened
coordinates again.

* Lower half. Every rectangle has r < b < t ≤ l+1. If c ≤ a then
  bᵢ < c ≤ a < lⱼ < bⱼ. Otherwise c ≥ a+2, so
  lⱼ+1 ≥ tⱼ > c ≥ a+2 and bᵢ ≤ lᵢ+1 < a+1 < lⱼ < bⱼ.
* Upper half. Every rectangle has r+1 ≤ b < t < l+2. If c ≥ a+2
  then tᵢ < lᵢ+2 < a+2 ≤ c < tⱼ. Otherwise c ≤ a, so
  tᵢ < bᵢ+1 < c+1 ≤ a+1 < lⱼ+1 < tⱼ.

Above the highest wall f every witness has c ≤ f(a), so
bᵢ < c ≤ f(a) < f(rⱼ) < bⱼ. Below the lowest wall the symmetric
argument gives tᵢ < f(lᵢ) < f(a) ≤ c < tⱼ. This proves the colouring.

## Measuring the required number of chains

For each required exchange use its open witness box
(rᵢ,lⱼ) × (bᵢ,tⱼ). Say one box precedes another if its right side
is at or left of the other's left side and its bottom is at or above
the other's top. This strict partial order runs northwest to southeast.
The minimum number of witness chains is exactly its **height**.

Indeed two such boxes cannot be hit by one increasing curve. Conversely
group boxes by longest predecessor chain length. Within a level seek
an increasing curve f. For each box (l,r) × (b,t) require f(l)<t
and f(r)>b. At each endpoint coordinate x the largest b with r ≤ x
is strictly below the smallest t with l ≥ x, or there would be a
comparable pair. Use finite outside sentinels for empty sets. The
midpoints of these bounds are nondecreasing, so perturb by a tiny
increasing sequence and interpolate. This curve meets every open
box in the level. Choose one point per box along it.

Consequently any superlinear loss in the pair setting requires long
sequences of these mutually incompatible witness boxes, even after
omitting O(k) more indices. In the other direction, if the second
graph also consists of pairs, the same necessity applies to the
first graph by exchanging the orders.

## Scope of the proof

[ChainBars.lean](../../LinearMatroid/ChainBars.lean) checks the local
order inequalities, the middle intersection, the incompatibility
test and the loss arithmetic. The coordinates in each finite set of
strict tests can be taken rational and scaled to integers, scaling
the half-gap too. The straightening, colouring and reduction are
written arguments. [TriangularTest.lean](../../LinearMatroid/TriangularTest.lean)
checks the rank charge given the marginal tests.

The bound is conditional on the comparisons available in the two
worlds. It does not establish a linear-cost way to obtain such a
transcript for every matroid.
