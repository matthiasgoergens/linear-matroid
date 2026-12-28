# How many winners need a large row release?

Fix any matroid M of rank r, any reference basis B of rows and a
strict cheap-first order. Write Pₓ for the labels cheaper than x,
G for the minimum basis and F(J) for the free winners after contracting
B − J. All labels including released rows compete. For x in G put

* aₓ equal to the smallest |J| with x in F(J),
* dₓ equal to the largest size of an inclusion-minimal T ⊆ B
  spanning x together with Pₓ.

Both numbers are positive. They depend on the hidden order. The
second is exactly the [prefix price](PREFIX_ROWS.md). The first
measures access by [small projections](PROJECTION_WIDTH.md).
The sets J and T play opposite roles. J has to hit every T, by
the greedy rank test, even when x itself is a row.

**For arbitrary matroids**, for every 0 < u < 1,

    Σ_{x in G} [1 − (1 − u^dₓ)^aₓ] ≤ ur.                       (1)

Consequently for t ≥ 0 and d ≥ 1,

    #{x in G : dₓ ≤ d and aₓ > t} ≤ 2r / (t+1)^(1/d).           (2)

**At width two** there is a sharper conclusion. Suppose every
winner has dₓ ≤ 2. Then

    #{x in G : aₓ > t} ≤ floor(r/(t+1)).                       (3)

This is tight. Even if the width promise holds only in a hidden
quotient of rank loss h, add just h to the bound. In particular,
the [all-pairs projection union](TABLE_ROUTE.md) certifies at least
ceil(2r/3) − h actual winners in expected O(n) comparisons. No
promise in the reversed dual is needed. Neither h nor the quotient
is input. On any other instance the output is still certified.

## One rank budget across all labels

Independently contract each row with probability u and release the
rest. Each free winner still wins globally by diminishing returns.
Exactly the number of contracted rows disappear from G, counting
contracted winners as absent. Thus the sum of the disappearance
probabilities is ur. More generally any random contracted set costs
its expected rank, even on dependent rows.

For fixed x call the minimal sets T explanations. A first proof
greedily packs disjoint explanations. Before the union reaches aₓ
it cannot hit every explanation, so there are at least ceil(aₓ/dₓ)
disjoint ones. Each is completely contracted with probability at
least u^dₓ, independently, and that event kills x.

**An adaptive test removes the divisor dₓ.** Start with no coins
seen. While fewer than aₓ released rows have been seen, pick any
explanation avoiding all of them. Reveal its unseen rows one at a
time until the first release. If there is none, x disappears and
the test stops. This includes a completely revealed explanation.
Otherwise we have exposed exactly one more release. On every history
the chance of stopping at this step is at least u^dₓ, since the
previously seen rows in this explanation are contracted. Survival
requires aₓ consecutive continuations. Summing proves (1).

Take u=(t+1)^(−1/d) in (1). Each counted term is at least
1−(1−1/(t+1))^(t+1) ≥ 1/2. At t=0 use the trivial bound.
This proves (2). No enumeration of witnesses or knowledge of the
order is required for the estimate.

There is a local strengthening. To charge aₓ > t at rate
1−(1−u^d)^(t+1) we only need **some** explanation of size at most d
avoiding each set of at most t releases. This may hold even in the
presence of large minimal explanations. For instance let x have a
singleton explanation and a disjoint explanation of size m in a
prefix contraction. For t=0 the singleton alone suffices.

## Counting large parallel classes

In the width-two case the rows modulo each actual prefix are
independent parallel classes and loops. Initially the rows are
independent. At a winning arrival pick a minimal explanation.
A singleton grounds a class. Two rows in distinct classes merge
the classes, by exchange in the three-element circuit with x.
To check there are no other dependencies take one representative
per class including the explaining rows. After contracting x drop
one explaining representative. The rest are independent and span,
and old parallelisms persist. Losing arrivals leave the state alone.

At a grounding x the minimum release size is exactly the size of
the grounded class. At a merge it is the **smaller** class size.
Indeed keeping any representative contracted supplies the class,
and the distinct classes are independent. Emptying either required
class prevents the span.

Count live classes of size greater than t. Such a class is born
only by merging two small ones, or at initialisation. Births use
disjoint sets of original rows since a large class never becomes
small again. Each costs at least t+1 rows. Each missed winner
decreases the live count by exactly one, either grounding a large
class or merging two large classes. Every other step preserves
the count or creates a class. This proves (3).

For equality partition the rows into groups of size t+1 with a
possible smaller remainder. In a binary representation present
the sums of consecutive rows along each group's path first, then
all identity rows. Path edges build the groups with a singleton
on at least one side of each merge, by scanning each path in order.
For t ≥ 1 exactly one grounding per full group is missed. For t=0
every winner is missed.

## Hidden quotient and a comparison algorithm

Let Q be a quotient of M on the same labels. Suppose in Q the
original rows at every prefix, including the empty one, form
independent parallel classes and loops. Initial large classes also
use disjoint rows, so the count above still applies. Every rank
increase in Q survives in M, including after any set of additional
contractions. Therefore every small release witnessing a Q winner
works in M. There are only h = r − rank(Q) other winners to lose.

Use the [two-row solver](ROW_SPLIT.md) with all original labels
as competitors. Formally add a parallel copy of each reference row
as an outsider with that row's priority, treating the references
only as coordinates. If a row is contracted its copy is a loop,
and otherwise its copy is the ordinary candidate. The free answers
are exactly F(J). By (3) the union of the pair answers leaves rank
at most floor(r/3)+h after contracting the reported winners.
The algorithm learns neither the table of answers nor the exceptional
coordinates.

This strengthens the single nomination round, whose guarantee at
width two is r/2. For a strict gain use disjoint pairs, with
their sums first. Singleton releases find just the sums. Pair
releases also find every winning identity row.

## A consequence for predictions on arbitrary inputs

The [packet and menu estimates](../prediction/RELEASE_TAIL.md) need a bound on
the number e of winners with aₓ > t. If b winners have dₓ > d,
one can substitute

    e ≤ b + 2r/(t+1)^(1/d)

without knowing any individual witness. For example, with an exact
menu of L candidate bases, learn one release at rate p and take a
candidate containing its free winners. The expected number of missed
global winners is at most

    b + 2r/(t+1)^(1/d) + t p^(−t)(ln L + 1).

At width two replace the first two terms by floor(r/(t+1))+h.
This tradeoff does not require computing the union of t-row projections.
It separates two issues. Small releases can collectively see many
winners while a single random release may rarely see particular ones.

[Combining pair projections](RELEASE_FOLD.md) now gives the
invariant for repeating this step at width two without quotient
loss. It shrinks every surviving minimum release size by at least
a factor of three. The arbitrary-matroid problem remains open.

## Formal scope

[ReleaseWitness.lean](../../LinearMatroid/ReleaseWitness.lean) proves
the disjoint packing given the local explanation property, the
simultaneous rank budget, the half bound and the inductive probability
inequality for an adaptive trial with integer masses. It also checks
the count given the class birth and closure rules. The probability
experiment, parallel-class count and algorithmic applications above
are written arguments.
