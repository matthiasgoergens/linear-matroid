# An exchange pair needs a sorted list at only one end

[Variation within a row](ROW_VARIATION.md) handles different starting ideals and variable probe budgets.

[Opposite answer packings](ANSWER_ROWS.md) give fractional row obstructions supported on tests forced in opposite directions by two answers.

[Directed probes](DIRECTED_PROBES.md) improve the bound to O(nk) by charging failed searches to discarded basis records.

Minimise in an arbitrary matroid. The current strict comparison order
is P, with public tie breaking. All work except comparisons is free.
Draw the [possible exchange graph](SWAP_COMPONENTS.md) G. A row at x
consists of any P-chain of neighbours of x. It covers the edges from
x to that chain.

**Theorem.** Suppose every induced subgraph on s labels has an edge
cover by at most ks rows, k ≥ 1. Then exact optimisation costs

    O(nk log(2k))

additional deterministic comparisons. Each edge need occur just once.
Different subgraphs may use unrelated covers. In particular it suffices
to orient G so that the outgoing neighbours at each vertex have width
at most k. Incoming neighbourhoods can have arbitrary width. One way
to find such an orientation is to repeatedly remove a vertex with
remaining neighbourhood width at most k and point its edges outward.

The earlier [local lists](LOCAL_ROWS.md) bound used both ends. Below
we also give a fractional test for the new hypothesis and a family
separating the two bills by a linear factor.

## Use each row in two directions

At any stage keep working with the original matroid and strengthened P.
Let s count the labels still ambiguous. Every current exchange joins
two such labels and was possible originally. Restrict an induced cover
to current edges, using D ≤ ks rows.

For one pass use all attainable **basis masks** B as records. There
are at most 2^s. Write Z for the order obtained by adjoining to P
all fundamental comparisons of B, then closing transitively. Its
extensions are exactly the orders with answer B. For each y write
U(y) for the largest strict prefix of y among these orders. It
consists of all labels outside the weak Z-upset of y.

For each row at v make two forecasts, omitting empty ones.

* Take the **last** chain member a with a < v in Z. Forecast a < v.
* Take the **first** chain member b with v < b in Z. Forecast v < b.

Give each forecast type its own copy of the row. Run the
[weighted probes](../prices/CHAIN_PROBE.md#the-row-lemma) on these
2D signed rows. A forecast is unresolved when its comparison can
go either way among all remaining orders, including orders with
answers different from its record.

Fix a remaining order t and use its record. We claim that the number
of t-winners that can still lose is at most the number of unresolved
signed rows of this record.

Use the [common tie order and trigger construction](LOCAL_ROWS.md#charging-all-uncertain-winners).
For clarity, take each such winner y and put it as late as possible
in the final transcript, ordering its maximal prefix V(y) by one
common final extension i. Call this completion p_y. Start at U(y)
and add V(y) in i order until y stops raising rank. This happens
because y loses over V(y). The trigger x forms a possible exchange
with y under the initial P and is absent from U(y). Hence y < x in
Z, while p_y puts x before y.

Choose any covering row for xy.

* At x, the last forecast predecessor is y or later on the chain.
  It follows x in p_y and precedes x in t. Charge the first sign.
  Two different targets on this row cannot use x as trigger. For
  y < z the set before the trigger for z contains the set before
  it for y together with y, by nesting of U and V and the common
  tie order. Thus x would already be spanned.
* At y, the first forecast successor is x or earlier on the chain.
  It precedes y in p_y and follows y in t. Charge the second sign.
  Only the centre y can charge this sign, however many triggers
  could have witnessed its loss.

This is the required injection. Using just the mask of losing row
centres could miss a trigger hosted at the target, which explains
the use of complete answer records here.

## Comparison bound

For any integer b ≥ 1, 2bD probes leave at most (2D+s)/b such
winners in each order by the row lemma. Run a second pass on the
reversed dual to count ambiguous losers as well. The first guarantee
persists as the transcript grows. Together these bound the entire
set of ambiguous labels, identified for free by enumeration.

For the advertised dependence on k use b = 12 + ⌈log₂(2k)⌉ probes
per signed row and multiply unresolved record weights by 1 + 4096
after each row. The weighted median probes leave at most a 2^(-b)
fraction of current weight unresolved. Each row therefore grows
total weight by a factor at most 1 + 1/(2k). Starting from unit
weights, the final total is at most

    2^s (1 + 1/(2k))^(2ks) ≤ 2^s exp(s) < 2^(3s)

for positive s. A record with h unresolved forecasts weighs at least
2^(12h). Each direction therefore leaves at most s/4 exceptions.
The two passes together halve s, and their geometric sum costs at
most 8bkn comparisons. There is no need to know k if we simply
use the current minimum D and replace k by max(1,D/s) at each stage.

## A fractional obstruction

On any induced subgraph assign nonnegative masses to its edges,
requiring the total on **every row** to be at most one. Write F
for the maximum total mass. If D is the minimum row cover size then

    F ≤ D ≤ 2F.

The first inequality follows by summing the row constraints. For
the second take a fractional row cover of cost F by finite LP
duality. Assign each edge to an endpoint supplying at least half
its coverage. At a vertex v each antichain of assigned neighbours
has size at most twice the fractional cost at v, since a row covers
at most one member of that antichain. By Dilworth's theorem partition
the assigned neighbours into that many chains. Sum over vertices.

Thus a sufficient condition is F ≤ ks on every induced subgraph.
If this fails there is a nonempty induced subgraph with a feasible
mass assignment of **weighted degree greater than k at every vertex**.
Indeed delete vertices of weighted degree at most k, keeping the
surviving masses unchanged. Exhaustion would cost at most ks total.
Conversely any such minimum degree forces density greater than k/2.

In particular if every matroid could be prepared with expected O(n)
comparisons so as to exclude these weighted cores for a universal k,
the general problem would have a linear expected bound. This is a
structural target. The obstruction is to the row cover criterion
alone, with no comparison lower bound implied.

## Quadratic separation on a truncated sum

Take two rank-r uniforms, r ≥ 2, in direct sum and truncate to
rank 2r−1. The first summand has two chains A,B of length r and
an antichain of r extra labels y_i for 0 ≤ i < r. Require the first
i members of A and the first r−1−i members of B before y_i. The
second summand has two chains C,D of length r. There are no other
constraints except transitivity.

No two extras can exchange. Their combined prerequisites contain
at least r first-summand labels, spanning both. But every y_i can
exchange with **every** c_j in C, indexed from 1. Take exactly the
prerequisites of y_i and the first j−1 members of C and r−j of D.
Both summands have rank r−1 on this ideal. Either next label can
win alone, and truncation allows only one.

Consequently the C centres alone require at least r² rows if each
must cover all its neighbours. With free choice of endpoint assign
all edges incident to extras to those extras. Every vertex now
needs at most four rows, one per chain. This separation concerns
the two structural tests. The matroid itself already admits simple
selection algorithms.

## Verification

[OrientedRows.lean](../../LinearMatroid/OrientedRows.lean) proves
the injection for signed rows given the covering, prefix and forecast
conditions. It uses the [local trigger lemmas](../../LinearMatroid/LocalRows.lean).
Construction of the forecasts from Z, iteration, fractional rounding
and the example are written arguments.
