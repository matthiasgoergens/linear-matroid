# Different starting ideals on one sorted row

[Posterior probes](POSTERIOR_ROWS.md) remove the advance pricing requirement for randomised prediction.

The [multiple-prefix test](HALL_INTERIOR.md) charges an unresolved
forecast up to once per starting ideal. Can we use a private ideal
for each winner and still charge only once? **No.** One unresolved
forecast can account for arbitrarily many errors. But we can charge
for changes of span separately on each row, and spend more probes
on the rows that can carry more errors.

## A row bound independent of the number of ideals

Fix the public order P and cover some possible exchanges by sorted
rows. Let p be a surviving prediction with basis H, and F(x) its
strict prefix at x. Use the [protection test](HALL_INTERIOR.md#a-prediction-test-for-arbitrary-skipped-edges)
with a separate P-ideal I(x) for each protected x in H. Thus x is
live over K(x) = F(x) ∪ I(x), which spans all its later uncovered
exchange neighbours. Set aside d unprotected winners.

Take one row with centre t and consider its protected leaves x in
row order. We can restrict to x before t in p. Choose nested sets
B(x), one fixed set R for the row, and a starting set U such that

    U ⊆ B(x) ⊆ K(x) ⊆ cl(B(x) ∪ R),
    B(x) ∪ {x} ⊆ B(x') whenever x precedes x' on this list.

For example take B(x) to be the intersection of K(x') over this
and all later leaves. This includes F(x). Take U to be the first
B and enlarge R only as needed to supply missing directions.
No order constraints are imposed on R. The empty list needs no
budget.

**Theorem.** The sign forecasting t before a leaf can be charged
at most

    r(U ∪ R ∪ {t}) − r(U) ≤ 1 + r(U ∪ R) − r(U)              (1)

times. The opposite sign costs at most one since its centre is the
erroneous prediction. In particular nested K sets give a unit bound
even with a different starting ideal at every leaf. More generally
it suffices to pay for the rank of supplementary directions modulo U.
The bound can also be capped by the list length.

**Proof.** Let G be the true basis and A its initial answer order.
For every protected extra winner x scan its strict A-predecessors
over K(x), using the same A-extension restricted to each list.
The first trigger is on a covered edge since all later uncovered
neighbours are spanned. It precedes x in A and follows it in p,
so its row's forecast is unresolved. Assign this charge to one
covering row.

Consider just the charges to t before a leaf. For such an x write
Q(x) for the scanned part before t. These sets are nested along
the row since the A-predecessor sets are nested and the scan order
is common. Put

    L(x) = B(x) ∪ Q(x),    J(x) = K(x) ∪ Q(x).

Then L(x) is contained in J(x), which lies in the span of L(x) ∪ R.
The label x raises rank over J(x) but dies after t is added. Hence
it raises rank over L(x) but dies over L(x) ∪ R ∪ {t}. Consider

    φ(L) = r(L ∪ R ∪ {t}) − r(L).

The potential never increases as L grows, and drops by one upon
adding x to its L(x). The next L contains the previous L and x.
Starting at U proves (1).

## Spending comparisons according to the bound

Give each signed row i a positive integer capacity cᵢ **before**
the probes. We need a surviving prediction and witnesses obeying
these caps afterwards. Equivalently we can test the caps for
each possible final transcript by free enumeration. The algorithm
cannot retroactively price the comparisons using a prediction that
was invalidated by them.

For m signed rows and at most 2ⁿ records run the [weighted median
probe](../prices/CHAIN_PROBE.md) at depth bᵢ = a cᵢ with a a
positive integer. Keep all old copies and add 2^(bᵢ) copies of each
survivor of this row's search. This at most doubles the total
mass. Every unresolved forecast retains all its copies in the
search. Hence for every record the sum of bᵢ over its unresolved
rows is at most n+m. One can instead settle a row completely by
binary search when this costs less. Thus

    comparisons ≤ Σᵢ min(a cᵢ, ⌈log₂(lengthᵢ + 1)⌉),
    |H−G| ≤ d + (n+m)/a.

For m = O(n), a sufficiently large constant a leaves arbitrarily
small linear error beyond d. The [repair criterion](HALL_DELAY.md#skipping-difficult-comparisons)
therefore needs a linear total price and expected d below 5n/64
by a fixed linear margin, with expected linear preparation. This
allows a few expensive rows and arbitrarily many distinct ideals.
We have no universal construction of such rows and witnesses.

## One row can carry k errors

In binary rank k ≥ 2 let x₁,…,xₖ be coordinate vectors. Add t equal
to their sum. For each j ≥ 2 add two more copies bⱼ,zⱼ of xⱼ.
The only public relations are the two chains

    x₁ < … < xₖ,       t < bₖ < … < b₂.

Take p with the x chain first, then the t chain, then all z.
For the truth reverse the two chains as blocks, keeping the z last.
The predicted basis is all x. The true basis is the t chain.

Cover only the row at t containing the x chain and singleton
rows for xᵢ versus zᵢ for i ≥ 2. These are possible exchanges.
For t versus xᵢ take the previous x and all zⱼ with j > i. For
the singleton take just the previous x. The true answer forces t
before x₁ by its fundamental circuit and hence before every x.
It forces neither orientation on any singleton. Indeed after the
t chain the z can all come before or after the x. Thus there is
just **one** unresolved signed forecast for this record on the
given transcript.

For xᵢ take I(xᵢ) to be the zⱼ with j > i. The context K(xᵢ)
spans every coordinate except i. Among later labels the only
uncovered potential problem is bᵢ when i ≥ 2. But when both bᵢ
and xᵢ are available, t, all bⱼ with j > i and all earlier x
are present. These already span xᵢ. Thus bᵢ cannot exchange with
it. All k winners are protected and all k scans trigger at t.
Taking B(xᵢ) = F(xᵢ), U empty and R all z gives equality in (1).

No alternative common ideal can protect even two leaves. For j > i,
zⱼ is an uncovered possible exchange with xᵢ. Use the earlier x,
t and all later z except zⱼ as witness. Hence protecting i requires
spanning xⱼ over its context. The same ideal at j then cannot
leave xⱼ live.

This is a sharp example for the error accounting on a transcript.
A single well-placed comparison can distinguish the displayed orders.

## Checks

[RowVariation.lean](../../LinearMatroid/RowVariation.lean) proves
the potential drop and the rank bound for traces with the stated
nesting and span properties. It also proves the variable-depth copy
budget and unresolved-depth inequality. Construction of the traces
from scans and the family proof are written arguments.
[Independent enumeration](../../scripts/check_row_variation.py)
checks every public ideal for ranks two through seven.
