# One-sided matching by delaying a Hall test set

[Intersecting losses](HALL_INTERIOR.md) proves matching if every hyperplane is spanned by its public interior.

[Passing charges forward](HALL_SPREAD.md) — Allowing charges to pass to later winners in the second answer order gives an unconditional Hall inequality.

[Local delay](LOCAL_HALL.md) weakens the nesting test by using only possible exchanges between winners.

Let P be a public strict comparison order, G an attainable minimum
basis, and A the order obtained by adding all fundamental exchange
comparisons at G to P and closing transitively. Every A-extension
has answer G. Fix a second P-extension p with answer H.

Join y in G−H to x in H if

* y and x are a [possible exchange](SWAP_COMPONENTS.md) under P,
* y precedes x in A, and
* x precedes y in p.

The second condition must hold across the entire first answer cell.
The third asks about the one particular order p. Common winners can
be partners.

**Theorem.** If A restricted to G has no induced pair of disjoint
two-element chains (a 2+2), there is a matching saturating G−H.
Equivalently this case covers interval orders on the first winners.
Neither a width bound nor any assumption on the second cell is needed.

The condition concerns the winners after taking the full transitive
closure. Paths through losers count. The proof needs to keep every
winner fixed while varying the first order. A [partial certificate](PARTIAL_HALL.md)
for just the targets can fail.

## A quantitative Hall inequality

Take any S ⊆ G−H. Write T = G−S. For each y in S form the row

    L(y) = {t in T : y precedes t in A}.

Choose any D ⊆ S whose rows are nested by inclusion. Then

    |N(S)| ≥ |D|.                                             (1)

The neighbourhood here is that of **all** S. The proof can change
which element of S witnesses each partner.

Two nonnested rows give an induced 2+2 by choosing a column in each
set difference. The rows must be incomparable, as must the columns,
and a reverse cross comparison would make the rows comparable.
Thus under the theorem's hypothesis take D = S and apply Hall.

More generally put δ equal to the maximum over S of the fewest
rows to omit to achieve nesting for that S. The columns remain
G−S throughout the test. By Hall with δ additional universal partners,
a matching covers all but at most δ targets. In particular if the
unrestricted conjecture fails, a deficient Hall test must split
an induced 2+2 with both lower ends in G−H and both upper ends in G−S.

## Arrange the first order

Choose a linear extension q of A delaying the D labels so that

    y in D, t in T, y before t in q  implies  y before t in A.   (2)

Here is an explicit construction. For each label u let C(u) consist
of the z in D preceding in A every member of T weakly above u.
Sort by increasing |C(u)|, breaking ties by any A-extension. Along
A the sets C(u) only grow.

For y in D and t in T with y not preceding t in A, every z in C(t)
precedes t. Thus L(z) contains t while L(y) does not. Nesting
implies L(z) contains L(y), so z belongs to C(y). Moreover y itself
belongs to C(y) and not to C(t). This puts t strictly earlier and
proves (2).

## Keep the partners, repair the witnesses

For each y in D use the [dot matching](EXCHANGE_COVER.md) between
q and p. It gives distinct x in H with x before y in p and y before
x in q. Crucially x raises rank over

    I = {labels before x in p} ∪ {labels before y in q}.

Indeed x and y are parallel nonloops over this P-ideal. If y
precedes x in A we already have an edge.

Otherwise x cannot be in G. If it were, it would belong to T since
it wins in p, contradicting (2). Choose another A-extension r putting
x as early as possible, so its strict prefix is exactly its strict
A-predecessors. Since x loses in r, adjoining that prefix to I in
r order eventually kills its rank gain. Let z be the trigger.

Immediately before z we have a P-ideal making both x and z available.
The rank drop makes them parallel nonloops. In particular z wins in
r by diminishing returns, so **z belongs to G**. It precedes x in A
and follows x in p since it was absent from I. It also follows y in
q, since it was absent from I and cannot equal y. If z belonged to
T, (2) would give y before z before x in A, a contradiction.

Thus z is in S and x belongs to N(S). This reasoning uses a different
r for each x, but keeps every distinct x from the original matching.
That proves (1).

## Skipping difficult comparisons

Take D₀ public sorted rows covering every possible exchange except
edges touching some h exceptional labels. Use the two signed
[forecasts](ORIENTED_ROWS.md) per row. For two surviving orders let
G be the first answer and H the second. If at most u signed forecasts
remain unresolved for G, then

    |G−H| ≤ δ + h + u.

Indeed in the near matching above, at most h matched pairs touch the
exceptions. Each other pair is forced in the first cell and reversed
in the second order, so its row's extreme forecast is unresolved.
Disjoint pairs charge distinct rows. In particular this holds with
any surviving answer as the prediction and the true answer in the
first role.

For every fixed ε > 0 one can get u ≤ εn with O_ε(n+D₀)
deterministic probes. Use the [directed probe](DIRECTED_PROBES.md)
analysis with integer weights, multiplying surviving unresolved
forecasts by 2^b for b ≥ 2/ε. Put k = max(1,⌈D₀/n⌉) and
K = 4k(2^b−1). A row completion grows weight by a factor at most
1 + (2^b−1)/K. Thus total weight is at most
2^n exp(2D₀/(4k)) ≤ 2^(2n), giving the claimed u. The weight loss
of a failed probe gives at most 2Kn failures as before.

By [thinned repair](../repair/THINNED_SQUARE.md), a preparation with
expected linear total comparison and row costs and
E[δ+h] ≤ (5/64−η)n for fixed η > 0 on every instance would suffice
for general linear expected comparisons. The factor two converts
missed winners to symmetric difference. The proof only needs the
defect for the true first answer and the chosen prediction. We do
not know a universal preparation.

## Lean scope

[HallDelay.lean](../../LinearMatroid/HallDelay.lean) constructs the
delayed order from nesting and proves (1), producing a duplicate-free
list of partners with the length of the retained target list. It
takes the answer-order properties, including existence of early
extensions, as hypotheses. Applying Hall's theorem, the induced 2+2
interpretation and the prediction corollary are written arguments.
