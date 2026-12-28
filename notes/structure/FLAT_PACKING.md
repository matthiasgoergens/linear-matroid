# Packing ordered minors by repeating a flat

**Update.** [Closing components](../general/SEAL.md) gives a general
O(n (1 + log* n)²) expected comparison bound and a transfer for
excluded direct sums without line bounds.

**Update.** [Price ranges](../prices/CIRCUIT_PRICES.md) give expected linear
comparisons when excluding a fixed direct sum of circuits, without
a field or line-length hypothesis.

**Update.** [The two-pattern theorem](PAIR_STAIR.md) characterises
bounded paired size on minor-closed classes without any field assumption.

**Theorem.** Fix ℓ ≥ 3. In any minor-closed class with no line
U(2,ℓ) as a minor, linear comparison bounds for excluding N₁, …, Nₜ
separately extend to excluding their direct sum. The same holds with
the long-line exclusion imposed on the dual class instead. The Nᵢ are
fixed nonempty matroids and may repeat. Bounds can be deterministic or
Las Vegas in worst-input expectation.

In particular this works over **every fixed finite field**, since a
two-dimensional space over a field of order q has q+1 one-dimensional
subspaces and representation survives minors. We use ℓ = q+2. The proof
also works without a representation. It replaces the binary
[matrix and Ramsey argument](BINARY_SPACERS.md) with a rank calculation
and gives explicit bounds.

A more general formulation allows any terminal solver. In an ordered
partition a **slice** on X is the restriction to X after contracting the
union of preceding parts. Suppose each slice where the solver is
unavailable contains a minor from a fixed finite list. If the allowed
inputs exclude sufficiently many direct-sum copies of each listed
matroid, linear comparisons suffice. We can also use several terminal
solvers with separate lists, as detailed below.

## Main lemma

Let r,s be nonnegative bounds on rank and nullity, respectively.
Set

    m = s+1,      d = mr,
    g(0) = 0,     g(i+1) = 1 + (ℓ−2) g(i),
    H = (1 + g(d))^s,
    K(1) = 1,     K(t+1) = m + H K(t) + 1.

If at least K(t) slices have rank ≤ r and nullity ≤ s, their ambient
matroid has a minor which is the direct sum of **t of these slices**.
They need not be isomorphic. The long-line exclusion is in force.

The only finiteness input is that a rank-d minor has at most g(d)
points, counting nonloop parallel classes. To see this, simplify, pick
one point x and contract it. Each point after contraction comes from
at most ℓ−2 other points on a line through x, giving the recurrence.
A flat of rank at most s is spanned by at most s points, so there are
at most H such flats, allowing a blank symbol. The same bounds work
for rank below d.

### Preprocessing slices

We may skip any part by contracting a basis of its slice and deleting
the rest. More generally we may replace **each** slice by a prescribed
minor of that slice, simultaneously. Within the slice choose an
independent basis of the prescribed contractions, extend by a basis of
the desired minor and complete to a basis of the slice. Contract the
first and last groups and delete all unwanted remaining labels. The
last group was independent over the desired ground after the first
contractions, so it does not change the desired ranks.

For clarity, these operations on one part preserve every earlier slice
because the contracted labels are independent over the whole preceding
prefix. They preserve the later slices because, once the retained part
is contracted too, the chosen basis spans the original part over that
prefix. Iterate. We can also group consecutive slices into one. Its
rank and nullity are the sums of theirs and each constituent is a
minor of the group.

### A repeated flat separates the tail

Induct on t, with a single slice immediate. For K(t+1) slices keep the
first m as a left part P. Choose a basis of each later slice. Their
union B₀ is independent over P and spans the remainder over P, by
telescoping ranks along the ordered partition.

In the projection M/B₀, of rank at most d, colour each later slice by
the flat spanned by its nonbasis labels. Its rank is at most s. At
least K(t)+1 later slices get one colour. Skip the others by contracting
their chosen bases and deleting their remaining labels. This leaves
the relevant projection ranks unchanged since those bases were already
contracted in the projection.

Write S for the first retained later slice, R for the union of the
others, and B for the union of their bases, excluding the basis of S.
Use ranks in this reduced matroid. The repeated colour says

    r(S ∪ R) = r(S ∪ B).

Indeed over all later bases the nonbasis labels of S span every other
retained nonbasis label. And B is independent over P ∪ S. Thus R has
rank |B| after contracting S alone and still has rank |B| after also
contracting P. Consequently

    M/S = ((M/S)|P) ⊕ (M/(P ∪ S))|R.

This follows by rank additivity, or by diminishing returns on every
subset of R. The right summand still presents the required K(t) slices.

### Why at least one left slice survives

Write Pᵢ for the first i left parts, starting with the empty set.
Track the integer

    f(i) = r(Pᵢ ∪ S) − r(Pᵢ).

It is nonincreasing. Its total drop is at most |S|−f(m), the nullity
of the slice S, hence at most s. Among m = s+1 steps at least one
has f(i)=f(i+1). For **every** subset Y of that left slice, the rank
gain of S over Pᵢ ∪ Y lies between these equal values. Rearranging,

    r(Pᵢ ∪ S ∪ Y) − r(Pᵢ ∪ S) = r(Pᵢ ∪ Y) − r(Pᵢ).

So this entire slice survives as a minor of the left summand. Keep it
and use induction on the right. This completes the packing lemma.

## Comparison consequences

For a terminal class with a linear solver, assume each nonterminal
slice has a minor among N₁,…,Nₖ. If tᵢ copies of Nᵢ in direct sum
are forbidden, there are at most

    ∑ᵢ (Kᵢ(tᵢ) − 1)

nonterminal slices in any ordered partition. Assign a witness type to
each and use preprocessing and packing separately for each type, with
its own rank and nullity bounds. This works for a single repeated
obstruction as well as a list.

If instead we have a solver for avoiding each Nᵢ separately, a
nonterminal slice contains every Nᵢ individually. Group k consecutive
nonterminal slices and assign them N₁,…,Nₖ in order. Replace each
by its assigned minor, then view the group as one slice. Each group
has rank and nullity bounded by the respective sums. With K(k) groups
the lemma gives a direct sum of k groups. Reduce a different summand
to each Nᵢ. Thus excluding their sum bounds the number of nonterminal
slices by k K(k)−1. The same argument works if each solver excludes a
finite family and every direct sum obtained by picking one member of
each family is forbidden. First pigeonhole the tuple of witnesses.

Use [median splitting](BINARY_SPACERS.md#splitting-the-real-weight-order)
on the actual order, stopping at terminal problems. With at most W bad
slices in any ordered partition, the splitting overhead is
O(n log(2+W)). Recognition uses free unweighted computation. Terminal
inputs are disjoint. Dualising reverses slices and dualises each, so
one can use the better of the primal and dual bounds when available.

For example, if a direct sum of t parallel pairs is excluded, apply
the lemma with r=s=1. Any slice having more than one basis has a
parallel-pair minor (contract all but two elements of a circuit and
restrict). A unique basis costs no comparisons. Here H=ℓ, so the
explicit deterministic bound is **O(nt log ℓ)**. More generally for a
fixed repeated obstruction the additional cost beyond terminal solves
is O(nt log ℓ), with constants depending on the obstruction.

## Why some hypothesis is needed for packing

Give each of h consecutive pairs an upper quota of i on the first i
pairs. Each pair in this order is a U(1,2) slice. Yet even **two**
parallel pairs in direct sum cannot occur as a minor. The quotas are
nested, a property preserved under deletion by intersecting the sets
with the residual ground, and under contraction of a nonloop by also
decreasing every containing quota by one. Loop contraction is deletion.
In a nested presentation each dependent pair of nonloops must lie
inside a quota-one set. Two such sets are comparable, so their union
would have rank at most one. This rules out the claimed minor.

This example has long lines. For h ≥ 2 leave the first two units of
quota free and contract one label from each pair numbered 3 through h.
The residual quotas are one on the first pair and two thereafter.
Retain just one label of the first pair to obtain U(2,h+1).
The [nested solver](../heaps/DIRECT.md) handles the original example in linear
comparisons. Failure of packing is no lower bound for optimisation.

## Formal scope

[FlatPacking.lean](../../LinearMatroid/FlatPacking.lean) proves the rank
separation and preservation identities from diminishing returns,
the integer plateau argument and their combination in `pack`. That
theorem identifies a surviving slice and proves rank additivity for
every subset on both sides under the displayed rank hypotheses. The
point bound, witness preparation, pigeonholing, induction and comparison
reduction are written proofs. No claim of priority is made.
