# Pay for a middle or cover its two extreme lists

[Sampling both shores](TRIPLE_SAMPLE.md) removes the overload term at a slowly growing multiplier on middle labels.

Here is a second approach to the [failed triples](BATCH_COVER.md).
It accepts ordinary covers, including double hits. The loss comes
from charging a middle more than once and from an explicit condition
on **both** lists of marked endpoints. There is no parity condition.

At each middle y take two arbitrary public lists Xᵧ,Zᵧ. In the batch
test these are the strict P-predecessors and the outsiders exchangeable
for y. The triples to hit are precisely

    x ∈ Xᵧ, z ∈ Zᵧ, w(x) ≥ w(z).

Use separate roles on the same n labels. Write A,B,K for an arbitrary
cover in the predecessor, middle and outsider roles. All estimates
compare with a cover chosen in full knowledge of the weights.

## A comparison guarantee

Fix an integer t ≥ 0 and ε > 0. For y outside B call it overloaded
if **both** lists have at least t+1 entries and

* the t+1 dearest members of Xᵧ all belong to A, and
* the t+1 cheapest members of Zᵧ all belong to K.

Let b count overloaded middles. In expected O_{t,ε}(n) comparisons
on each order we return a valid cover of expected total role size
at most

    |A| + |K| + (2t+1)|B| + b + εn.                         (1)

We can take the minimum over all covers on the right. In particular,
a bound of t on *either* marked list size at every unpaid middle
suffices to eliminate b. The shorter marked side may vary arbitrarily.
One can use t = 0 when the benchmark pays on just one endpoint side
per unpaid middle, or more generally when one unmarked extreme is
present at each. Empty lists never cause trouble.

## Exact stars and one extra rectangle

Find the t dearest predecessors H and t cheapest outsiders L at
each middle, stopping at exhaustion. Use t rounds of [batched
extrema](../../THEORY.md#verification-and-sampling) per side. In
the next round take the dearest remaining predecessor u and cheapest
remaining outsider v where present. All these computations together
use expected linear comparisons for fixed t.

Replace the pairs at y by at most 2t+1 Cartesian products.

1. For every i in H use {i} times all z in Zᵧ with w(z) ≤ w(i).
2. For every j in L use all x in Xᵧ with w(x) ≥ w(j) times {j}.
3. If both tails are nonempty use one product

       {x ∈ Xᵧ − H : w(x) ≥ w(v)} × {z ∈ Zᵧ − L : w(z) ≤ w(u)}.

The first two kinds are exact, with harmless duplication. Every
remaining true pair belongs to the last rectangle. We only need
the **definitions** of its shores. Learning their entire membership
could cost too much.

Suppose y is outside B and an uncovered pair x,z appears in the
last rectangle. Since z is unmarked and w(z) ≤ w(u), every member
of H and u itself must be marked. Similarly x is unmarked and
w(x) ≥ w(v), forcing every member of L and v into K. This proves
overload. Thus A,K pay for every product except possibly all products
at B and one product per overloaded middle.

## Optimise the products together

Use the [two-list cut](../certificates/WITNESS_CUT.md) independently
at each product but with common endpoint vertices. For each product
add an always present edge c—d. Join each left member x to c and
each right member z to d. All left labels and all d vertices lie on
one side of this graph. Covering the central edge costs one compulsory
unit. Paying twice allows the algorithm to ignore that product.

There is one detail about comparisons. The two tests at a product
may have **different** threshold keys. They need no comparison to
make the central edge present. In the pivot algorithm simply include
this public edge in every active graph where it is eligible, testing
public neighbours directly at the prefix step. The suffix correction
already knows those edges. All other proposals compare an endpoint
with the corresponding threshold key, with the direction and tie
rule chosen to include equality. Singleton memberships are public.
Equivalently give each c its left threshold and each d its right
threshold and run the scan with the central edges precomputed.
The pivot symmetry and descent estimates only use the resulting
fixed graph. Within a shore use a consistent tie convention by
placing predecessor copies after their thresholds and outsider
copies before theirs.

With q products the optimum graph cover costs at most q plus the
first four terms of (1). Indeed, when one whole shore is bought,
select the centre adjacent to the other shore. Otherwise take both.
Conversely, given any graph cover, take its selected endpoints and
pay once for each middle with at least one doubly paid product.
Every true triple is covered. This costs at most the graph cover
size minus q. Since q ≤ (2t+1)n and taking both centres always
suffices, [pivot descent](../certificates/PIVOT_DESCENT.md) with
relative tolerance min(1,ε/(4t+2)) proves (1).

For the proposed basis W the output size plus D bounds the misses.
A benchmark with E[D + |A| + |K| + (2t+1)|B| + b] ≤ cn for fixed
c < 5/64 on every required minor suffices for exact expected linear
comparisons by [thinned repair](../repair/THINNED_SQUARE.md), taking
ε sufficiently small. No such universal preparation is known.

## Why the last rectangle matters

In the [binary example](PARITY_COVER.md#a-binary-separation-and-a-repair-with-one-extra-bit)
the first and last exceptional labels X,Z cover everything. With
t = 1 the tails have no true pairs. With t = 0 the product instead
includes the disjoint artificial triples xᵢ,yᵢ,zᵢ, costing at least m.

For any fixed t replace X by t+1 coloops and Z by t+1 parallel
copies of the sum. Keep the weight groups and P as before. All
2(t+1) exceptional labels still suffice, but after trimming t there
is at least one exception on each side. Every artificial triple
above survives in its tail rectangle. Thus b cannot simply be
omitted in this algorithm. Splitting the predecessor bit at every
exceptional coloop according to whether the outsider is a sum copy
still solves the example by binary equations.

[Lean](../../LinearMatroid/TripleTrim.lean) checks coverage by the
three kinds of products and the two simultaneous forced lists.
[WitnessCut](../../LinearMatroid/WitnessCut.lean) supplies the
two-centre cover identities. The comparison analysis is written.
