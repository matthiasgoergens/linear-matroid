# How many new comparisons can a changed forecast cost?

[Omitting swaps](MERGE_BARRIER.md) can require sorting even when one proposal needs no movement. [Price buckets](PRICE_BUCKETS.md) remove the graph-size charge for shared shortcuts with few distinct disabled prices.

[Merge before lifting](VIRTUAL_MERGE.md) can reduce q comparisons to one. Clamping a running count on a single worst order gives the exact relaxed preparation distance.

Keep a running basis D. A new forecast C is also a basis. We want
to retain the better count on every cheap prefix, as in the
[price merge](PRICE_MERGE.md), reusing the comparisons already made.

Let P be the public partial order, cheaper first. Write B(S)=|B ∩ S|.
Define the following **preparation distance** using only public data.

    L = min |E − D| over bases E satisfying E(I) ≥ C(I)
        for every ideal I of P.

Find E by free unweighted search. Merge D and E using L comparisons.
The answer dominates D and C on every remaining possible prefix.
In particular one can keep adding forecasts at a cost bounded by
the sum of the successive L's. There is no charge for the size of
the menu beyond producing it and paying for those merges.

**Theorem.** For each compatible order π let Lπ be the same minimum
with just the prefixes of π. Then

    L = max_π Lπ.                                               (1)

The basis in the definition of Lπ can depend on the entire hidden order.
A uniform bound on those separate costs gives one public basis at the
same bound. We need never discover the worst order.

There is an exact certificate. Take any nested sequence of ideals
∅ = I₀ ⊂ I₁ ⊂ ... ⊂ Iₘ. Then

    L = max over sequences Σ_{j=1}^m
           [ C(Iⱼ) − r(Iⱼ₋₁ ∪ (D ∩ Iⱼ)) ].                    (2)

Allow the empty sequence. L bounds the extra comparisons from above.
It need not be the optimal comparison cost. For instance, if C is
already known to dominate D, simply return C.

## Why a chain suffices

For the lower bound, an admissible E must take at least the bracketed
quantity from (Iⱼ − Iⱼ₋₁) − D. Indeed its remaining elements in Iⱼ
fit in the displayed rank. These strips are disjoint. This proves the
bound even for Lπ if π visits all the ideals in the chain.

For equality use [transfer layers](TRANSFER_LAYERS.md) with a cost
on the final basis. Here are the details to cover integrality and signs.
Let p be zero on D and one elsewhere. Starting at the indicator of C,
move nonnegative flow on all public arrows from dearer to cheaper.
Require the final vector e to lie in the matroid base polytope and
minimise p·e. For an integral e, the attainable bases are exactly the
admissible E. Flow can only increase counts on ideals. Conversely match
each member of C to a weakly earlier member of E. Hall's condition on
any group of tickets follows by taking its downward closure.

There is an integral optimum. Flows form a bounded polytope since the
arrows are acyclic and each initial segment of a topological order
can send out at most the total initial mass. At a vertex group labels
by identical membership in all sets tight at e. Each group has integer
mass. Indeed the tight sets are closed under intersection and union,
and the group of x is the smallest tight set containing x minus the
union of its tight subsets omitting x. After contracting groups the
positive flow edges form an undirected forest, counting a loop or
two parallel edges as a cycle. Otherwise perturb around a cycle in
either direction. Group totals and hence all tight ranks stay fixed,
and sufficiently small perturbations respect all other inequalities.
The base polytope uses just the total equality and all upper rank
bounds, which already imply nonnegativity by taking complements.
Leaf elimination in the forest now gives integer flows from the
integer net changes. Thus the programme has value L.

Dualise the equation C + inflow − outflow − e = 0 with multiplier h.
Minimising over flows requires h to be weakly higher at cheaper labels.
Minimising over e gives, by finite linear programming duality,

    L = max_h [ h·C − max_{basis B} (h−p)·B ].

Take an optimal h. Add a common constant so min h ≥ 1. Round every
coordinate to floor(hₓ+u) with the same uniform u in [0,1). Public
inequalities survive. Since p is integral, a greedy basis maximising
h−p still maximises the rounded scores, which preserve the weak order
up to ties. The expected dual value is unchanged, so an integral optimum
exists. At integer level t ≥ 1 write Jₜ = {x : hₓ ≥ t}. The corresponding
level of h−p is Jₜ₊₁ ∪ (D ∩ Jₜ). Greedy fills every such level to rank.
Summing and reversing the levels gives (2). Repeated ideals contribute
nonpositive terms and can be dropped. Finally every chain of ideals
extends to one compatible order by sorting the successive differences
topologically. Its lower bound for Lπ gives (1).

## Reading the certificate on one order

Use the [rank profile](../exchanges/RANK_PROFILE.md) of D on π.
Draw an interval for each improving dot from its entering outsider
to its departing row. It covers a prefix if the outsider has entered
and the row has not. At a chosen cut Iⱼ earn C(Iⱼ)−D(Iⱼ). Subtract
one for each interval covering both this cut and the preceding chosen
cut. Indeed the number of these bridges is exactly

    r(Iⱼ₋₁ ∪ (D ∩ Iⱼ)) − D(Iⱼ)

by the rectangle formula. Equivalently Lπ is the minimum number of
intervals needed to cover each prefix I with multiplicity at least
max(0,C(I)−D(I)). This is a statement about the number, without claiming
that swapping an arbitrary optimal interval subfamily gives a basis.

To see it, minimise the sum of interval variables between zero and one
subject to the coverage demands. The consecutive-ones matrix is totally
unimodular. In any square submatrix, differencing successive rows leaves
at most one +1 and one −1 in each column, so expansion on a sparse
column or summing the rows proves the determinant bound. The primal
and dual therefore have integral optima. For integral cut prices the
dual earns demand times price and pays, for each interval, its total
price above one if positive. Prices above one can be lowered to one,
since all the intervals at that cut then refund a unit per unit lost
and there are at least as many as the demand. Discard zero-demand cuts.
Each interval is charged once per consecutive pair of selected cuts it
covers. This is precisely (2) on π, where nonpositive gain cuts may
also be omitted.

## One change can cost the full rank

Suppose D already dominates a previous forecast B, and C is one
exchange from B. On every ideal the new demand is at most one.
Thus L is the maximum, in one compatible order, of the number of cuts
where C beats D by one with **no interval covering two chosen cuts**.
Indeed the first chosen cut costs no bridge, and a later cut paying
at least one bridge can be dropped without decreasing the score.
Skipping that cut can only decrease the next bridge count.

Here is a graphic example where L and the true additional comparison
cost are both the full rank q. Use a star with spokes d₁,...,d_q.
Take a parallel copy c₁ of d₁ and edges cᵢ joining consecutive leaves
i−1 and i for i ≥ 2. Use the three spanning trees

    D = all spokes,   C = all c's,   B = C − c₁ + d_q.

First merge D with B by comparing dᵢ against cᵢ₊₁ for i=1,...,q−1,
always finding dᵢ cheaper. These are legal symmetric exchanges.
Replacing dᵢ in the star reconnects leaf i via i+1. In the other tree
the remaining path i,...,q hangs from d_q, and cutting its first edge
and adding dᵢ preserves a tree. The output is D.

Now present C. Even promise that the order consists of the consecutive
blocks {dᵢ,cᵢ} in increasing i. Every orientation inside every block is
consistent with all old answers. D and C each fill every block boundary
to rank. At the first position inside a block, one of them fills the
new rank too. Hence a dominating output must take the cheaper member of
every block. Every such choice is a tree, since each new leaf connects
back to the existing tree. All 2^q distinct answers remain possible.
This requires q comparisons in the worst case, also in expectation
under independent fair bits for any exact randomised algorithm.
[Price merging](PRICE_MERGE.md) attains q.

This refutes a per-update bound depending only on the change since
the last proposal, even after a genuine merge. It leaves open an
amortised linear bound over a walk of linear length, or a cheaper
offline way to dominate all its bases.

## Checks

[MergeDistance.bound](../../LinearMatroid/MergeDistance.lean) proves
the disjoint-strip lower bound from the rank constraints and domination.
The integrality, duality, interval interpretation and lower-bound
example are written proofs. [An exhaustive check](../../scripts/check_merge_distance.py)
compares the direct optimum, worst compatible order and chain maximum
on 20,880 four-label instances, enumerating every labelled matroid,
both input bases and every partial order up to relabelling.
