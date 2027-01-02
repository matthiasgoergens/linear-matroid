# Linear comparisons from locally sorted exchange neighbourhoods

[Directed probes](DIRECTED_PROBES.md) now give O(nk) deterministic comparisons, even when each edge appears at only one endpoint.

[One endpoint suffices](ORIENTED_ROWS.md) for every exchange pair. The two row bills can differ by a linear factor.

Fix an arbitrary matroid and a known partial order P. We minimise
in a hidden linear extension, with public tie breaking. Count only
weight comparisons. Draw the [possible exchanges](SWAP_COMPONENTS.md)
under P. A row consists of a centre x and a P-chain of neighbours
of x. A probe compares x to one entry of its row.

**Theorem.** If each label's neighbourhood can be covered by at most
k rows centred there, exact optimisation takes O(nk log(2k)) further
deterministic comparisons for k ≥ 1. With no edges the answer is
already fixed. In particular bounded local width gives linear
comparisons. No common chain partition or ordering of the targets
is assumed. Lists can overlap arbitrarily.

The degree can be large. For instance in a rank-r uniform matroid
on two sorted chains of length r, opposite positions i and r+1−i
can exchange. To get a dense example, use three chains of length r
and rank r. Positions i,j on different chains with i+j ≤ r+1
can exchange by filling the prefix with the required predecessors
and r+1−i−j members of the third chain. The local width is at most
two. Direct sums of these examples have unbounded global width.

## One pass with arbitrary targets

Choose any targets T. For each x cover just its neighbours in T,
using D rows in total and m distinct centres. A chain can replace
an arbitrary number of individual edges in this bill.

With bD probes we can ensure that in **every** remaining order
at most (D+m)/b winning targets can lose in another remaining order.
Use another bD probes on the reversed dual to get the corresponding
statement for losing targets. In particular at most 2(D+m)/b target
memberships are ambiguous in total. This bounds the union of the
uncertainties, even if no two orders witness them all. Identify them
by enumeration.

### A menu of records

As in the [single chain argument](CHAIN_LOSERS.md), try all subsets
L of the m centres as required losers. Keep each feasible record.
For target y let U(y) be the union of all strict y prefixes of
P-extensions respecting L. This is itself an attainable prefix by
the splice argument. Choose a witnessing order q_y. For y < z in
P we have

    U(y) ∪ {y} ⊆ U(z).

Indeed every prefix contributing to the left occurs within a prefix
contributing to the right. We need no joint realisation across
incomparable targets.

In the row at x forecast the last entry y for which x is absent
from U(y), or zero if there is none. This initial segment consists
of the entries forced before x under the loss requirements. Use
the [weighted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma).
There are at most 2^m records, so each leaves at most (D+m)/b
unresolved forecasts after the probes.

### Charging all uncertain winners

Fix any extension t of the final transcript P'. Use the record L
of centres losing in t. Each target y winning in t also wins in
q_y. Otherwise [direct exchange](DIRECT_EXCHANGE.md) would give a
neighbour losing in t and winning in q_y, contrary to L.

For each such y that can still lose, take its largest possible
strict prefix V(y) under P'. This consists of all labels outside
the weak P'-upset of y. It is an ideal and y loses over it by
monotonicity of span. Order V(y) by the restriction of **one common
linear extension** i of P', then take y and finish legally. Call
this order p_y. The common tie order will matter.

Start at U(y) and add the members of V(y) in order i until y stops
raising rank. Write x for the trigger. Just before it we have

    A(y) = U(y) ∪ {v in V(y) preceding x in i}.

This is an ideal of P making x and y available. They are parallel
nonloops over it. Thus x is a centre, y belongs to some row at x,
and x is absent from U(y). The row forecast is y or a later z.
Order p_y puts x before y and hence before z. Order t puts z before
x since x is absent from U(z). This forecast remains unresolved.

**Why no row pays twice.** Suppose the same x triggers for targets
y < z on its row. We have V(y) ⊆ V(z). Since the scans use the same
tie order, A(y) ∪ {y} ⊆ A(z). But x is spanned over A(y) ∪ {y}
and raises rank over A(z), impossible. This proves the pass bound.

## Repeating

Take T to be all currently ambiguous labels, numbering s. Use
the original matroid throughout. After more comparisons every
possible edge was already possible, and both endpoints must still
be ambiguous. Thus D ≤ ks and m ≤ s. In the reversed dual the same
edges suffice since an adjacent swap changes a basis exactly when
it changes its complement. With b = 8k the two passes leave at most
s/2 labels. Summing gives at most 32k²n comparisons.

For the sharper dependence, in each direction use
b = 12 + ⌈log₂ k⌉. After the b median probes per row multiply the
weights of surviving records by 1 + 4096. Each row grows total
weight by a factor at most 1 + 1/k. Thus final weight is at most

    2^s (1 + 1/k)^(ks) ≤ 2^s exp(s) < 2^(3s)

for s positive. A record with h unresolved forecasts weighs at
least 2^(12h), hence h ≤ s/4. Again the two passes halve s.
The total is at most 4kn(12 + ⌈log₂ k⌉).

The open preparation question is how cheaply one can obtain these
local lists, or cover only a constant fraction of targets with O(n)
rows per recursive instance. Sparse average width suffices for a
single reduction. Repetition of the exact bound above uses control
of the row count on the surviving labels.

## Lean scope

[LocalRows.lean](../../LinearMatroid/LocalRows.lean) proves the
exchange witness, nested prefixes, the common tie-order implication,
the no-collision argument and the 8k halving arithmetic. It uses
[ChainLosers.lean](../../LinearMatroid/ChainLosers.lean) for the
prefix framework. Constructing the two order families together with
the probes, dualisation, iteration and the improved k dependence
are written arguments.
