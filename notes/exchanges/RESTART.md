# Rematching between greedy disagreements

[Reordering across marks](MARK_SPAN.md) uses a rank-at-most-k
matroid to decide which labels can move earlier. It can recover
almost every pair when restarting gives zero, but a rank-one
example defeats the new rule in both directions.

Two orders P,Q have greedy bases G,H with d = |G−H|. Remove k labels
from the two [reversed exchange graphs](DOT_CELLS.md). We want
disjoint inversions between the differing basis members, connected in
both surviving graphs. Call the two component partitions rows and
columns. Work after contracting common winners and deleting common
losers, as usual.

**Theorem.** The number of runs in Q can be arbitrary. Use the
[common second basis reduction](ROW_WINDOW.md#a-common-second-basis).
There are at most k marked X labels in Q. Just before each mark m
measure the excess

    h(m) = number of Y so far − number of X so far.

We can match at least

    d − k − Σ_m h(m)

pairs. In particular bounded *average* excess at marked positions
suffices for O(k) loss. High peaks elsewhere cost nothing. We can
charge still less by counting each affected pair only once.

In contrast to [testing whole rows](ROW_WINDOW.md), a single row can
alternate between X and Y throughout Q. Unlike [the component
bound](REFIT.md), a single crossing component can contain all labels.
The proof changes partners even for pairs whose intervals contain
no marks. Keeping those pairs unchanged can fail arbitrarily badly.

## The objects used in the test

For clarity, first fix the removed labels according to G in matroid
A and according to H in B, contracting winners and deleting losers.
In A recompute the Q basis. Contract winners common to P and Q in A
and delete common losers there. In B make the opposite fixings to
preserve its Q basis. The new ground consists of complementary sets
X,Y of size n ≥ d−k each. X wins in A under P. Y wins under Q in
both. The fundamental graphs at X in A and Y in B are induced from
the original bases, so their reversed edges respect rows and columns
respectively. See [the one-sided reduction](REFIT.md#applying-the-test).

Let R be the ordinary restriction of the original reduced matroid to
these 2n labels. On any order the R answer contains both the A and B
answers, by diminishing returns. Mark the R winners outside Y in Q.
There are r(R)−n ≤ k marks. On any contiguous unmarked interval the
two local rank functions coincide after contracting the earlier
prefix. Indeed the R rank increment over the whole interval equals
that in A and B. Each individual increment in R dominates the other
two even after any reordering of the interval. Thus all increments
agree, including after putting any desired subset first.

Take the [canonical dots](INVERSION_MATCH.md) of P,Q in A. Each
x in X has a unique partner y in Y. These pairs biject X with Y
and satisfy P(x) < P(y), Q(y) < Q(x). Define

    cost = number of dots x → y with a mark in (Q(y),Q(x)].

The right endpoint counts. The exact lower bound proved below is
**n − cost**. Each mark is covered by exactly h(m) intervals, since
each Y opens a pair and each X closes one. This proves the stated
bound even if many marks charge the same dot.

## One common reordering

Split Q at marks, leaving each mark a singleton. Form T by sorting
each maximal unmarked interval in P order, keeping the intervals
and singletons in Q order. This is a proof order for two known
worlds. Constructing it is not a step charged to a weight algorithm.

Take any uncharged x → y. Write I = [l,h) for the interval containing
both endpoints, in Q positions. The dot means that x raises rank in
A over the union of its strict P prefix and the strict Q prefix of y,
but ceases to do so upon adding y. Replacing P by T only shrinks the
first union. Indeed any new predecessor lies before l in Q.

Consequently x wins in T and its new dot x → z for T,Q satisfies

    Q(y) ≤ Q(z) < Q(x),       P(x) < P(z).

For the first inequality, x still raises rank before the old drop
position. The second follows from the dot direction since x loses
in Q. Both endpoints lie in I, where T agrees with P. The new z is
a Y label. All these new partners are distinct since we used a
single T and transposed dots are functional.

## Why the new pairs respect both old graphs

The new dot test involves the strict T prefix before x, the strict
Q prefix before z and the two endpoints. It includes everything before
I and nothing after I. Local rank equality therefore gives the same
dot in B. At the Q basis Y of B the transposed dot connects its
endpoints by exchanges reversing under T. All such exchanges reverse
under P too, since T agrees with at least one of P,Q on each pair.
Hence the endpoints are in the same column.

For rows, the T basis may differ from X. Here is the reason the
**original** X supports still suffice. Let D be the union of the
strict T and Q prefixes in the new dot test. For u in D or equal
to z, every X support member b outside D must be in u's row.
Otherwise that exchange would be nonreversing, putting b before u
in both P and Q, hence also in T. This forces b into D, including
when u = z by the strict Q inequality. Basis labels support themselves.

Now contract X ∩ D. In the remaining restriction to the basis and
the labels of D and z, each surviving support lies within its own
row. Thus the restriction is a direct sum by rows. Contracting the
rest of D preserves the separation. The dot makes x and z parallel
nonloops there, so they must share a row. This is the support cut
argument of [dot matching](DOT_CELLS.md#why-the-same-pairs-work-on-both-sides).

## A binary example with many changed partners

Let m be positive even. Use coordinate basis h,y₀,…,yₘ over GF(2).
Set x₀ = h (a distinct parallel label), and for i positive put

    xᵢ = yᵢ                  for odd i,
    xᵢ = yᵢ + yᵢ₋₁           for even i,
    g  = h + y₀ + Σ_{i>0} xᵢ.

Start P with g,x₀, then take blocks xᵢ,xᵢ₋₁,yᵢ,yᵢ₋₁ for even i
decreasing from m to 2. Finish with y₀,h. Use

    Q = h, y₀, y₁,x₁, y₂,x₂, …, yₘ,xₘ, x₀,g.

The greedy bases are g with all x and h with all y, respectively,
by triangularity on each two-index block. Remove g,h. In A we have
x₀ = y₀ + Σ_{i>0} xᵢ. All x share a row via y₀. In B, x₀ is a loop.
The positive-index columns consist of consecutive odd-even blocks
and y₀ is isolated. The only mark in R is x₀ at the very end.

In A the original dots send x₀ to yₘ and xᵢ to yᵢ₋₁ for positive i.
Indeed each positive-index initial segment of y spans the corresponding
initial segment of x. For xᵢ the earlier P blocks and any earlier x
in its own block span exactly the higher positive x coordinates,
in addition to x₀. The last missing lower coordinate that lets x₀
recover xᵢ arrives at yᵢ₋₁. Thus 1+m/2 dots cross columns, including
m/2 with **no mark in their interval**.

Moving x₀ to the end in T gives xᵢ → yᵢ for all i positive. This
matches m pairs, the best possible since x₀ is isolated in B.
The only charged old dot was x₀ → yₘ. The recomputed reversed graph
at Y in A is connected through x₀ and the two-index blocks, so
discarding the whole crossing component would lose everything.

## Verification

[Restart.lean](../../LinearMatroid/Restart.lean) proves protection and
monotonicity of the new partner, transfer of the dot, both support
cut certificates, and injectivity in theorem `rematch`. It proves
local agreement from rank dominance and equal slice totals, plus the
interval counting bounds. The reduction, construction of the common
order, and assembly over the intervals are written arguments.
[Binary checks](../../experiments/restart.py) compute both dot maps and
the supports directly for m = 2,4,8,16,32,64.

The theorem leaves open what to do when many distinct dot intervals
contain a mark. Even a single mark may be covered by a linear number
of intervals. There is no general linear comparison bound here yet.
