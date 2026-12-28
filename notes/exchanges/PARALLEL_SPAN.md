# Move the prerequisites of a mark first

[Match the prefix and keep its surplus](PREFIX_PIVOT.md) bypasses
long prerequisite chains at a rank cost for switching contractions.
In auxiliary rank one this gives loss at most four beyond the initial
reduction when the prefix switch preserves columns.

The [pay or restart rule](BATCH_SPAN.md) pays for every run before
a mark, even if most of those runs have nothing to do with it.
We can instead pay for the depth of its dependencies. The schedule
only occurs in the proof of robust disagreement matching. It need
not be found by a comparison algorithm.

Use the [common basis reduction](RESTART.md#the-objects-used-in-the-test).
On two shores X,Y of size n ≥ d−k, A takes X in P and Y in Q,
B takes Y in Q. The ordinary restriction R dominates the rank
increments of both. N = R/Y on X has rank w ≤ k. A pair x,y
is allowed if it lies in one row and one column and satisfies
P(x) < P(y), Q(y) < Q(x). Write A(x), B(x) for the fundamental
supports of x at Y in the two matroids. Both precede x in Q.

## A bound computable from the two orders

For each y in Y require x in X as a prerequisite if either

* x can be replaced by y at X in A and they lie in different rows, or
* they share both parts and x precedes y in both orders.

In the first case x also precedes y in both orders by the definition
of rows and optimality in P. Draw arcs z → y for z in **A(x)** for
every such prerequisite. All arcs point forward in Q. Give each y
depth one plus the maximum depth of an incoming neighbour, taking
empty maxima to be zero. Put

    t(x) = max depth among A(x) ∪ B(x).

**Theorem.** For any basis F of N we can match at least

    n − 4 Σ_{x in F} t(x)

allowed pairs. Choose a minimum weight basis for t. Equivalently
pay four times the residual rank of N before each depth, after
contracting all x with both supports at smaller depths. Indeed
greedy on t fills the rank of every sublevel set.

Each arc passes through an intervening X in Q. Thus t is at most
the number of Y runs preceding x, recovering the pay-everywhere
bound. There can be arbitrarily many levels after the last
necessary one. For rank one we pay only for the **earliest ready
nonloop**, regardless of the positions of the loops.

## Proof

Fix D ⊆ X and S ⊆ Y with no allowed pair between them. From P,
promote Y labels to a growing initial segment, leaving all others
in P order. Within each depth promote S first and then the rest.
No X ever has to move explicitly. Each promotion adds a member of
the independent set Y to the front segment. Among X, winners can
only be lost, by diminishing returns. At most one is lost per
promotion since only the promoted label can newly win and the basis
size stays fixed. All X eventually lose.

Consider the S batch at depth j. Let W be the earlier levels.
For a test promote just the batch members in a chosen subset of
rows. Compare the A and B scans on the order W, test, remaining P.
The following two uses of closure are different.

1. **Local predictions.** For A alone, virtually put all X spanned
   by W in A *before* W. This can change decisions within the new
   prefix. After W every rank test is unchanged, including a loss
   for each virtually moved X if encountered again. Every cross-row
   exchange into W or the test now has its X endpoint first, by
   the A prerequisites. For the remaining Y the P constraints still
   hold. Thus the [zero crossing theorem](IMPROVING_CUTS.md) applies
   to A in rows. B needs no virtual moves. Its cross-column
   constraints put Y before X, preserved by every promotion.
2. **Counting disagreements.** Put K = {x : t(x) < j}. We may insert
   K into the prefix for *both* scans without affecting subsequent
   decisions, since both span K from W. In R this consumes at least
   r_N(K) extra rank by diminishing returns from W to Y. More
   explicitly, R and A agree on W, and the rank gap R−A is
   nondecreasing under inclusion, ending at w. At W ∪ K it is at
   least r_N(K). So in the subsequent scan at most w−r_N(K) R
   winners are absent from A. The same holds for B. Their bits
   therefore differ at most 2(w−r_N(K)) times after W, with K
   omitted or repeated as losers.

Now colour rows independently red with probability one half and
test the red rows. Take any x in D that loses its A place during
the full S batch. It was unspanned in A at W. Its row in the
virtual order sees exactly the full or empty test at x according
to its own colour. Its B column bit is independent of this colour.
Indeed a batch y in the same cell must precede x in P. Otherwise
it follows x also in Q by absence of allowed pairs, making x a
prerequisite and already spanned in A. So the colour of x's row
cannot affect the within-column predecessors of x.

Each such x contributes half a disagreement in expectation. Hence
at most 4(w−r_N(K)) members of D lose in this batch. The residual
rank is at most the number of F members with t ≥ j. Summing over
levels and allowing one loss per promotion outside S gives

    |D| + |S| ≤ n + 4 Σ_{x in F} t(x).

Bipartite matching duality proves the theorem.

### Schedules tailored to a Hall obstruction

In the second prerequisite rule one may restrict attention to
x in D, y in S. Even there it suffices for **either** A(x) or B(x)
to be entirely in W. If B already spans x its bit stays zero,
which gives the same independence. Thus for these prerequisites
use the smaller of the two support maxima, retaining A alone for
cross-row prerequisites. Moreover between paid batches we can
promote ready labels outside S one by one until none remain.
These promotions already have a budget of n−|S|. Use the first
paid round by the end of which both supports are present as t(x),
counting any following free cascade in that round and allowing
round zero. The proof applies unchanged to this particular D,S.
A matching guarantee needs a uniform bound over all obstructions.

## One late mark in a binary example

Use independent binary coordinates h and all the Y labels. There
are m chain labels yᵢ, m tail labels uᵢ and a special label s in Y.
Use the following X labels and one further exceptional label g.

    xᵢ = y₁ + ... + yᵢ
    vᵢ = uᵢ + y₁
    a  = s + h
    g  = h + y₁

In P put h, a, all vᵢ first. Then for i from 1 to m put xᵢ and,
if i > 1, yᵢ₋₁. Finish with yₘ, all uᵢ, s, g. In Q put g, then
successive pairs yᵢ,xᵢ, then all uᵢ, s, a, all vᵢ, h.
Greedy takes h and X in P and g and Y in Q, by the displayed
relations. Remove h,g. Contracting h gives A and contracting g
gives B, deleting the other exception each time. Y wins in Q
also for A. In N only a is a nonloop.

The rows are diagonal pairs since in A, yᵢ = xᵢ + xᵢ₋₁ for i > 1,
uᵢ = vᵢ + x₁ and s = a. Only the diagonal exchanges reverse in Q.
The columns form one component since each xᵢ for i > 1 precedes
both yᵢ₋₁ and yᵢ in P, and vᵢ and a each link to y₁ and their
own partner in B. Hence the chain forces m levels. The sole mark
a has m+1 preceding runs and excess m+1, so paying or restarting
there costs at least m+1. Yet s and y₁ have depth one, and these
are the entire combined supports of a. Our charge is four.
This separates the bounds for this orientation. The actual
diagonal matching is perfect.

[Lean](../../LinearMatroid/ParallelSpan.lean) checks virtual insertion,
the residual rank bound for arbitrary W, the batch bound given
local tests satisfying the coin hypotheses, and the summation over
release times. Construction of the local tests, scheduling, matching
duality and the example are written arguments. No universal bound
on minimum total release time is claimed.
