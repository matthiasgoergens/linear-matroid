# Routing the missing winners, and predicting with a matching

[Contracting a prediction after deleting exceptions](THIN_RESTRICTION.md)
preserves every rejection. Across rank fractions from 1/4 to 1/2,
a fixed gain over random overlap with this certificate would suffice
for linear comparisons.

[Exact worst-case error](SLOT_PACKING.md) for fundamental slots
is the sum of local deficiencies. An explicit order attains every
term simultaneously.

[Repeated dates](../projections/SPLIT_DEFICIT.md) give the right number of places
for the missing winners. We can also locate the places. There is a
known acyclic network in which **every independent set after contracting
the reported winners admits vertex-disjoint paths from the extra
copies**. The paths need not be computed.

A second result uses the same supports as an auxiliary matching
problem. The prediction error is at most the sum of **local rank
deficiencies of the strongly connected components**. In particular
a feedback vertex set of size f suffices for at most f missed
winners, even if all vertices can reach the cycles. We give a binary
example attaining the bound with global rank deficiency only one.

## Make one slot per date occurrence

Fix any basis B of rank q. A slot is a cocircuit C, with its date
equal to the cheapest member. Its pivot is one row in C. Order q
slots with distinct pivots so each C avoids all later pivots. For
example, fundamental cocircuits work. Here is another system that
uses the [two-row search](../projections/ROW_SPLIT.md), with every label competing.
Use candidate copies for the rows and identify them with originals
in the supports.

Root each nominee group's pair tree arbitrarily. A root uses its
fundamental cocircuit. For an edge from parent i to child j with
common singleton nominee w, give j the slot

    C = E − cl((B − {i,j}) ∪ {w}).

The set inside closure has rank q−1. Adding either endpoint gives
a basis since w can replace the other. Thus C contains both endpoints
and no other row. Its cheapest member is exactly the second projected
winner. Ordering parents before children gives the required triangular
form. The dates have already been paid for by the pair search, and
constructing the supports uses no weight comparisons.

**Hall inequality.** Every label set A has rank at most the number
of slots meeting it. Start with A and add the pivots of all slots
avoiding A in reverse order. Each raises rank, since its own
cocircuit avoids everything present. The final rank is at most q.
In particular every independent set can be matched to distinct
incident slots, by Hall's theorem on all its subsets. This recovers
the prefix inequality since a slot meets a cheap prefix precisely
when its date lies there.

## Disjoint routes

Let U be the distinct dates, all true winners by the cocircuit test.
Reserve one incident slot of date u for each u in U. Keep the other
slots as individual sources. Make a vertex for each label.

* A source points to every label in its support.
* A date u points to every **other** label in its reserved support.

All label-to-label arcs strictly increase in price. The first step
can reach the source's own date. No sorting is needed to build the
graph. Labels outside U are sinks.

For any independent set X of M/U match U ∪ X to slots as above.
Start at each x in X and trace its matched slot backwards. If
reserved for u, continue from u to its own matched slot. The slot
cannot be reserved for the current label. At the start this follows
from x outside U, and subsequently that slot already matched the
preceding label. Prices therefore strictly decrease between labels.
The paths reach sources and cannot meet by injectivity of the
matching and the reservation. Reverse them.

In particular the missed winners use **every** source once. The
price of the source date is strictly below that of the sink. Even
a separator of internal date vertices can constrain how many winners
are possible together. More precisely the rank of any sink set in
M/U is at most its maximum linkage size. This is an upper bound.
Independence in the network need not imply independence in M.

## A prediction theorem for any cocircuit system

Take q slots admitting the triangular pivots above. Optimise the
transversal matroid on the labels with slot neighbourhoods C: a set
is feasible if it has a matching into slots. It has rank q. Write Y
for its optimum and fix any perfect matching i ↦ yᵢ of slots to Y.
Draw i → j for distinct slots if yⱼ belongs to Cᵢ.

For a strongly connected component D let

    Y_D = {yᵢ : i ∈ D},        Z_D = E − ⋃_{i ∈ D} Cᵢ,
    g_D = r(Z_D ∪ Y_D) − r(Z_D).

The computation of these numbers in the original matroid is free.
For the true optimum G,

    |G − Y| ≤ Σ_D (|D| − g_D).                                (1)

One may first throw away **any** f slots and their matched labels,
take components on the surviving slots and add f to the right side.
Keep the same ground set when forming Z_D. In particular if the
surviving graph is acyclic then each singleton contributes zero
since its matched label is in its cocircuit. The best such bound
over all matchings and deletions requires no more comparisons.

### Proof

In each surviving D take I_D ⊆ Y_D of size g_D independent over Z_D.
Put I = ⋃ I_D. **Every member of I wins in the restriction to
I ∪ (E − Y).** The deletion of the other predicted labels is
important. We do not claim membership in G individually.

Fix yᵢ in I. Let W be the union of components reachable from its
component, including that component, and Z the labels avoiding all
slots in W. An outsider x outside Y meeting a slot in W is dearer
than yᵢ. Indeed follow a simple directed path from i to such a slot,
shift the matched labels backwards along the path and put x at the
end. This exchanges yᵢ for x in the transversal, proving the price
inequality. Also every retained matched label outside W lies in Z,
since otherwise there would be an outgoing arc.

Add the sets I_D for D in W over Z in topological order, tails
before heads. Each addition gains its entire size. All earlier sets
avoid D's slots because a backward arc would violate the order,
and Z ⊆ Z_D. Use independence over Z_D and diminishing returns.
Thus yᵢ is independent over Z and the other retained labels of W.
This covers all its cheaper predecessors in the restriction.

Every true winner outside Y persists in the restriction, so

    |G − Y| + |I| ≤ q.

This proves (1), including the deletion variant.

## What this buys

For the [sparse transversal algorithm](ADAPTIVE_BALLS.md) the
auxiliary solve takes expected O(n) comparisons if the supports
have O(n) total incidences. The pair construction costs expected
O(n) as well. More generally any cheap method for obtaining Y
suffices. The price inequalities alone can also be verified in
one batch of shared minima, one per slot asking for the cheapest
outside label meeting any reachable slot.

For example, using the fundamental cocircuits of a binary matrix
[I | A], g_D is just the rank of the diagonal block with rows D
and matched columns Y_D. Dense cycles can cost nothing. With a
computable error bound k from (1), [key repair](../general/KEY_SEAL.md) gives
expected O(n + k H log₂³(2H)) further comparisons for H = 1 + log* n,
using at most 2k wrong bits. By [fresh prediction](../repair/SQUARE_REPAIR.md)
a universal expected linear preparation of this kind with expected
k ≤ n/24 would suffice for expected linear comparisons. We have
no such guarantee on unrestricted inputs. The supports can be
dense, and even sparse systems can have large deficiencies.

## Global rank loss one, arbitrarily many wrong labels

Take m binary coordinate pairs aᵢ,bᵢ, using all coordinate vectors
as the reference basis. Add labels

    uᵢ = aᵢ + bᵢ,      v₁ = u₁,      vᵢ = uᵢ + aᵢ₋₁  (i > 1).

Use fundamental slots. Scan uᵢ,vᵢ,aᵢ for i = 1,…,m in increasing
index, then all bᵢ. The transversal takes uᵢ and vᵢ in every block.
They match locally, and the prefix through block i touches only
the first 2i slots. The true greedy scan instead takes uᵢ and aᵢ
since all previous coordinate pairs have been spanned. Thus the
prediction misses m winners. Its rank is 2m−1 since it spans all
uᵢ and the first m−1 vectors aᵢ. The directed components are the
individual pairs with arcs going forward between successive pairs.
Each has local gain one. Both (1) and the feedback bound are tight.

[Lean](../../LinearMatroid/SplitRoutes.lean) checks the support rank
inequality, edge pivot and closure lemmas, and the rank induction,
restricted-winner and counting steps in the prediction proof.
The Hall application, path construction, graph decomposition and
comparison bounds are written arguments.
