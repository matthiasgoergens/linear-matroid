# Putting outsiders in the wrong gaps, safely

[One random anchor](ANCHOR_BALLOT.md) suffices for a bounded-error duel with a constant fractional gap, using fewer than twice the anchor count in comparisons.

[A directed cut](DUEL_CUT.md) gives linear comparison duels for small maximum cuts or large median cuts. Greedy joint extensions expose the paired case.

[Parallel sampling](PARALLEL_SLOTS.md) gives a round trade-off and a linear expected comparison bound for a single threshold in logarithmic rounds.

The [prescribed-anchor duel](ANCHOR_BARRIER.md) needs Θ(m³) comparisons
in one round over a field at the minimum m = 2k+1 anchors. With the
**same anchors**, O(m log(m+1)) adaptive comparisons suffice on
**every matroid**, regardless of the distance between the bases.
The previous [reserve split](RESERVE_SPLIT.md) uses 4k+1 anchors
for the same asymptotic deterministic cost when enough are available.

## Two matroids and an ordered list of thresholds

Let U and V be any two matroids on X, with ranks a and b. We know the
order of m external keys. Let Tᵢ be the unknown subset of X cheaper
than key i, with ties broken consistently. We may query x against i.

**Interpolation theorem.** In at most (a+b) ceil(log₂(m+1)) queries
we can put every outsider in a gap between keys, including the two
end gaps. Writing Cᵢ for the outsiders placed before key i, we guarantee

    Cᵢ ⊆ cl_U(Tᵢ),       X−Cᵢ ⊆ cl_V(X−Tᵢ).

These inclusions hold simultaneously for every completion of the
transcript. The output need not describe a possible completion.
An outsider put too early is redundant given the real early labels
in U. One put too late is redundant given the real late labels in V.

Set C₀ = T₀ = ∅ and Cₘ₊₁ = Tₘ₊₁ = X. Recurse between established
cuts A = Cₗ and B = Cᵣ. Stop for adjacent indices. Otherwise take
a middle index i and run

    L = A
    R = X−B
    for x in B−A, in any order
        if x in cl_U(L)            put x in L
        else if x in cl_V(R)       put x in R
        else if x cheaper than i   put x in L
        else                       put x in R
    Cᵢ = L

Recurse on both intervals. Initially L and R are spanned by their
respective true sides at i by nesting of the true cuts. Each free
placement preserves this by transitivity of closure. Each paid
placement is on the true side. We end with A ⊆ L ⊆ B and R = X−L.

Every comparison raises r_U(L)+r_V(R) by one. Thus its node costs at most

    Δ(A,B) = r_U(B)−r_U(A) + r_V(X−A)−r_V(X−B).

The children's budgets add to exactly Δ(A,B). Sum by depth.
The bound is independent of |X| in the comparison model. Scanning
all the labels and evaluating ranks can still be expensive.

For two free matroids on a = b labels, the only legal assignment
gives the actual gaps. All (m+1)^a assignments occur, so the order
of growth is sharp for interpolation. This lower bound says nothing
about needing all these gaps to decide a duel.

## Unequal ranks

At a split with C = Cᵢ, the cost is exactly

    r_U(C)−r_U(A) + r_V(X−C)−r_V(X−B).

The first term is the forward rank increment in the **left** child
and the second is the reverse increment in the **right** child.
Each increment splits additively down to the leaves. Thus every unit
of forward rank pays only for left turns on its path and every unit
of reverse rank only for right turns.

For any nonnegative integers p,q with binom(p+q,p) ≥ m+1 we can
therefore pay at most ap+bq. A tree allowing p left and q right
turns has that many leaves by Pascal's recursion, with one leaf
when either allowance is zero. Prune sibling leaves until the desired
size and assign gaps in order. For instance p=1, q=m gives a+bm,
linear in a if bm ≤ a. If either rank vanishes we can place everything
on the side with zero rank for free.

## Deciding the duel

Use the [local reduction](LOCAL_LIST.md) to obtain disjoint bases A,X
of size d > 2k in M. Choose any m = 2k+1 anchors Y in A, and forbid
comparisons touching Z = A−Y. Sort Y. Apply interpolation on X with
the restrictions of U = M/Z and V = M*/Z. Both have rank at most m
on X. Use the resulting fictional order on X ∪ Y, breaking ties inside
each gap arbitrarily.

Scan U cheap first and V dear first. No anchor wins both scans.
Indeed insert Z anywhere into this fictional order. A win after
contracting Z survives putting just some of Z before the anchor.
Two wins would contradict complementary greedy bases in M and M*.

Every fictional anchor **loss** in U is a true loss in U. The earlier
anchors are identical and the fictional earlier outsiders are spanned
by the real earlier ones. The reverse inclusion guarantee gives the
same implication in V. Thus the two true loss counts sum to at least
m, and the fictional counts already tell us which exceeds k.
By local completion, each U loss counts against A and each V loss
against X, using the reversed dual for the latter. This rules out
one proposal for every consistent input, even without a promise.

We can also replace X in the interpolation and scans by the fixed
[rectangle pool](ANCHOR_BARRIER.md#hitting-the-necessary-comparisons).
That pool preserves impossibility of a double win for every order.
Losses persist on restoring omitted outsiders.

## Where this leaves prediction

With Z empty the two scans are complementary on the same ground set,
so this also determines every anchor's actual greedy membership.
In that case the rank sum on X can be as large as the ground set size.
With Z large we get the cheap duel, but the losses are local and do
not identify global winners. To use the [prediction reduction](../repair/PREDICT.md)
we still need to find a good proposal or cheaply reuse tests across
many proposals. Even a perfect pairwise test does not supply a list.

[Lean](../../LinearMatroid/SpanSlots.lean) proves the balanced
comparison-tree bound and the transfer of a loss under a common
context. The unequal-rank refinement and application to duels are
paper arguments. The [executable check](../../scripts/check_span_slots.py)
tests both tree choices, the inclusions and the duel on small instances.
