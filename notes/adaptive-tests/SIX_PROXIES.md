# One comparison buys exactly one Vámos block

Suppose we can optimise a simpler matroid for free **after** choosing
it. What can we predict by adapting that choice to the prices?

On t disjoint Vámos copies allow the following strategy. Inspect the
unweighted input, make comparisons, then name one proxy matroid on
the same labels. The prediction is its greedy bit vector in the true
order. The proxy may couple all the blocks. Allow all minors of unions
with every constituent repeated at least three times, with arbitrary
auxiliary labels. For any real k between 0 and t the optimal worst-case
expected Hamming error using at most k expected preliminary comparisons
on every order is exactly

    (t − k)/3.

Thus with no comparisons the optimal error is n/24 bits for n=8t.
If the proxy must have the right rank this is n/48 missed winners.
The same bounds hold if proxies are restricted to minors of transversal
matroids. All expectations are over private coins. The result is about
choosing the proxy, and does not count the cost of solving it. Nor
does it bound predictions obtained by postprocessing its answer.

## The six repairs of a single block

Use the four pairs A,B,C,D of [the obstruction](UNION_OBSTRUCTION.md).
The rank-four bases are all four-sets except AB,AC,AD,BC,BD. Toggle
one of the six pair unions, including CD, in this forbidden list.
Each resulting matroid is a rank-four truncation of a transversal
matroid. Use a graph of resources, one edge for each leg. Both labels
of a leg can use either endpoint. Match labels to distinct resources.

* Toggle CD. Take a four-edge star.
* Toggle AB. Take a four-cycle with A,B opposite and C,D opposite.
* Toggle AC. Use edges A=01, B=02, C=24, D=03. Interchanging A,B
  and/or C,D gives the other three cases.

Two complete legs fail precisely when the edges meet. Any three
distinct edges cover at least four resources in these triangle-free
simple graphs. Thus Hall's test passes for every other four-set
and for every smaller set. To truncate, route matched resources
through four common exits of unit capacity. This is a transversal
minor by the [dummy construction](UNION_OBSTRUCTION.md#arbitrarily-high-multiplicities),
and hence available at any multiplicity. Disjoint sums preserve
these constructions.

In all seven matroids, greedy takes the first three labels, then
the fourth unless the first four form a forbidden set, in which
case it takes the fifth. Thus at most one toggle changes any given
answer, costing two bits. A uniform toggle has expected error at
most 1/3. To pay one comparison instead, compare a fixed a in A with
a fixed c in C. If a is cheaper toggle CD, otherwise toggle AB.
The toggled set cannot be the first four. Do this on k blocks and
use the uniform rule elsewhere, randomising between consecutive
integers for a fractional budget. This works for arbitrary interleaving.

## Six prefix tests suffice, even with dependencies inside legs

The obstruction actually excludes the following rank data alone.

    A=B=2,   AB=AC=AD=BC=BD=3,   CD=ABC=ABD=ABCD=4.

Here letters denote ranks of leg unions. CD forces C and D to have
rank two too. There is no need to know which triples are independent.

To verify this strengthening, use the normalised cost f(T) from the
[common price proof](UNION_OBSTRUCTION.md#a-common-price). Lift a
visible set X to a **pair** (X,T) with T visible only inside X, paying

    f(T) + |X| − |T ∩ E|.

This domain is closed under meets and joins. The extra term is
modular. All sets now have optimal lifts, even if they have coloops.
At empty visible trace nonempty lifts still have positive cost.
The proof with F,U,W,V,Y goes through verbatim on pairs. Its only
visible lower bounds are the displayed ranks and their consequences.
In the sorting step take the greedy supports on the T coordinates
and add the modular term. The five-column map preserves the domain
because the membership row for a visible element in T is contained
in its row in X and the map is monotone. Thus it still forces cost
at least 16 from 15, a contradiction.

Use the following six orders of legs, breaking ties within each leg
by a fixed label order.

    ABCD   ACBD   ADBC   BCAD   BDAC   CDAB

Agreement of all six greedy outputs would give every displayed
rank by counting winners in prefixes. A rank-four proxy therefore
makes at least two errors in total across the six tests. Any other
rank makes at least one on each test.

## The lower bound with adaptive comparisons

Present the blocks consecutively in fixed order, choosing one of
the six tests independently and uniformly within each. Freeze the
private coins and all blocks except block i. If a run ever compares
two labels inside i, it reaches its first such comparison on **all**
six variants. Cross-block comparisons cannot reveal the variant.
Otherwise the selected proxy is identical on all six.

In the latter case contract all earlier blocks in that proxy and
delete all later ones. Greedy on block i is precisely greedy on this
minor. This step is why coupling blocks cannot help. By the six tests
the average bit error on i is at least 1/3. In either case

    3 E[errors on i] + E[comparisons inside i] ≥ 1.

Average and sum. At least one fixed order incurs expected error
at least (t−k)/3, as required. In fact equality in the tradeoff is
available with proxies that are themselves easy to solve.

## An adaptive substitution with hidden inputs

The positive part also works inside a larger rank presentation by
[local submodular tables](LOCAL_TRANSPORT.md). Suppose a Vámos rank
term has just a and c visible as above. Its other six arguments may
be shared hidden variables. Make the same one comparison. At **every**
visible prefix and every assignment of hidden variables the toggled
input is impossible. The two local rank functions differ only at that
input. Thus substitution preserves all prefix minima simultaneously,
even in a cyclic incidence graph. This works in parallel for any
number of such terms and comparisons can be reused.

In particular this can remove nontransversal local obstructions before
a network solve. A truncated transversal rank on selected inputs is a
minimum cut cost by the matching network with a final capacity-four
arc. For each input bit charge one when it is set and its slot vertex
is outside the cut, using a directed arc. Shared input bits are
therefore allowed. The rest of the presentation must separately have
a cut representation to obtain a network. The resulting cost need
only agree with the original on the actual prefixes. If the resulting
visible function is required to be a matroid rank, a sufficient
condition is that the minimum is zero at empty input and each visible
bit occurs only as the tail of one unit arc. Submodularity and unit
increments then suffice. This local replacement avoids computing any
optimal hidden assignment.

[Lean](../../LinearMatroid/SixProxies.lean) proves detection from the six
profiles and the conditional error-versus-comparisons inequality under
the stated rank exclusion and transcript stability. The exclusion
and averaging arguments are written proofs. Run
`python3 -B scripts/check_six_proxies.py` to check the resource graphs and
both upper bounds on all 40,320 orders.
