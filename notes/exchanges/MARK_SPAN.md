# Reordering across marks using a small matroid

[Pay for a mark or restart there](BATCH_SPAN.md) bounds matching
loss by a choice at each marked position. A loopless rank-one
auxiliary matroid now costs at most four additional pairs even
with arbitrarily many runs.

After deleting k labels from two reversed exchange graphs, can we
match the remaining disagreements by inversions inside both component
partitions? [Restarting at marks](RESTART.md) works when few pairs
span a marked position. Here we allow a label to move past a mark
as soon as a span test permits it.

**Theorem.** Form the [same reduction](RESTART.md#the-objects-used-in-the-test).
On the surviving ground X ∪ Y, the first matroid A selects X in order
P and Y in order Q. The second matroid B selects Y in Q. Both sets
have size n ≥ d−k, where d was the original number of disagreements
on each side. R is the ordinary restriction before the contractions.
Use the auxiliary matroid

    N = R / Y    on X,       rank(N) = r(R)−n ≤ k.

Choose any order T satisfying two precedence rules.

1. Keep comparisons on which P and Q agree.
2. Before placing x ∈ X ahead of y ∈ Y, require that the X labels
   strictly before y in **Q** span x in N.

Then we can match **every x in X that wins under T in A**. Each
gets a distinct y in Y, with P(x) < P(y) and Q(y) < Q(x), connected
in both surviving graphs. The matching uses the dots of T,Q in A.
This is a structural test on two orders, with no assumption that
a comparison algorithm knows them.

## How to choose the order

The marks of RESTART are precisely the greedy basis of N in Q.
Indeed along the Q scan all Y win in R. Adding the remaining Y to
any prefix raises rank by exactly their count, by taking them in Q
order. Thus the marginal of the next X is unchanged by putting all
Y first. The marks seen so far span all X seen so far in N.

Consequently each x has a release position, the first mark after
which the marks so far span x, or the beginning for a loop.
Rule 2 is just a list of precedences y before x for the Y labels
before that release. Q satisfies both rules, so extensions exist.
Sorting each unmarked interval in P order satisfies them too. We
can optimise the retained winner count by searching the extensions,
or by a longest path on ideals of these precedences. Appending a
ready x scores one if it raises A rank over the ideal, zero otherwise.
Appending a y scores zero. Each transition enlarges the ideal by one.
The old proof order is one candidate, so the best score is at least
the [restart guarantee](RESTART.md).

A sufficient test avoiding rank scores is to add all X-to-Y
fundamental exchanges in A as precedences except those incident to
a chosen cover C of labels. If the resulting graph is acyclic, its
topological order loses at most |C| winners. This is the
[improving cut bound](IMPROVING_CUTS.md) applied to singleton blocks.
To check acyclicity, first draw rule 1 and the retained exchanges.
These all respect P. A cycle after adding rule 2 exists exactly if
some rule 2 arc y → x has a return path x to y in the first graph.
Indeed on any cycle choose a rule 2 arc whose target x has latest
release. Follow the cycle from x to the tail y' of its next rule 2
arc. Then y' also precedes the release of x, so y' → x closes this
path alone.

## Why a new dot transfers

Fix x ∈ X winning in A under T. Its unique dot x → y for T,Q
has y in Y, T(x) < T(y) and Q(y) < Q(x). Rule 1 forces P(x) < P(y).
Write U for the strict Q prefix of y and V for U together with all Y
and the strict T prefix of y.

For M equal to A or B, the difference r_R(D)−r_M(D) increases weakly
with D. This is diminishing returns for the contracted labels.
The difference is constant from U to U ∪ Y since adding the rest
of Y in Q order raises all three ranks by the same amount. Rule 2
says that extending U ∪ Y to V adds no R rank. Thus the difference
is constant **throughout the entire interval of sets from U to V**.

The dot test compares the marginal of x over the union of U and
the strict T prefix of x, before and after adjoining y. All four
sets are between U and V. The dot therefore holds in B as well.
Transposing gives a connection in the reversed B graph at Y because
any Q exchange reversing in T reverses in P. At X in A use the
[original support cut proof](RESTART.md#why-the-new-pairs-respect-both-old-graphs).
It uses only rule 1 and x winning in P. Partners are distinct by
uniqueness of the transposed dots.

## A gain with no loops in N

Over GF(2) start with coordinate labels y₀,…,yₘ,y★,h,j. Add

    xᵢ = yᵢ + h     (0 ≤ i ≤ m),     x★ = y★ + j,
    g = x₀,                            f = x★,

with distinct labels for parallel copies. Put h,j first in P, then
all X in index order with the star last, all Y likewise, then g,f.
Use Q in the order

    g,f, y₀,x₀, y₁,…,yₘ,y★, x★,x₁,…,xₘ, h,j.

The bases are h,j with X and g,f with Y. Remove the four extras.
A contracts h,j so its ordinary pairs are parallel. B contracts g,f.
Both take Y in Q. In N the numbered X form one parallel class and
the star is independent of it. Neither class consists of loops.

The marks x₀ and x★ hit every original dot interval, giving a zero
restart bound. Yet T can put y₀ first, then x₀,…,xₘ, then the
remaining Y and finally x★. This respects both rules because x₀
already spans all numbered X in N. It retains m winners. This is
optimal for the matching problem here since x₀ and x★ are loops in B.

## A rank-one obstruction in both directions

Over the rationals take coordinate labels y₁,…,yₙ,h. Add xᵢ = yᵢ+h
and g = h−Σ yᵢ. Give P the order h,X,Y,g and Q the order g,Y,X,h.
The two indicated prefixes h,X and g,Y are bases. Remove h and g.
In A after contracting h all pairs are parallel. In B after contracting
g the X columns in Y coordinates are I+J for the all-ones matrix J.
Its inverse is I−J/(n+1). Both matrices have full support, so every
diagonal pair exchanges in both bases and a perfect matching exists.

However R/Y has rank one with no loops, and all Y precede all X in Q.
Rule 2 forces all Y first in T and the score is zero. Even changing Q
while preserving Y optimal in B cannot help, by full support. In the
opposite orientation R/X has rank one with no loops as well, and
the inverse matrix forces X before Y for X optimal in B. The same
obstruction applies. This limits the sufficient rule even with a free
choice of compatible orders. The [direct exchange test](DENSE_SPLIT.md)
can use the diagonal matching here.

## Verification

[MarkSpan.lean](../../LinearMatroid/MarkSpan.lean) proves the prefix rank
identity, the span implication, dot transfer and `matchWinner` from
the two precedence rules, rank-increment dominance, a common Q optimum
and fundamental supports. The last theorem includes both cut certificates
and partner injectivity. The reduction, order search, cover criterion
and examples are written arguments. [Executable checks](../../experiments/mark_span.py)
use binary and exact integer elimination for the two families.
