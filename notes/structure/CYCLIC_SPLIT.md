# Repairing a relaxed basis at its first failure

Minimise in a fixed strict order (break ties by label). Only weight comparisons
are charged. In particular, enumeration of flats can be extremely expensive
in machine time.

**Theorem.** Choose any laminar family of sets and give them their ranks as
upper quotas, including the whole ground set. Let h be the maximum number
of *omitted nonempty proper cyclic flats* in a strict inclusion chain.
A minimum basis of the original matroid can be found deterministically in
O((1+h)n) comparisons.

A flat contains every label it spans. A cyclic flat is a flat that is a union
of circuits, or equivalently has no coloops in its restriction. Thus h measures
nesting among missing constraints. An arbitrarily large antichain costs just
one extra pass. There is no bound required on how many members of the
relaxed answer need to change.

## One pass

Write M for the current matroid, G for its unknown greedy basis, and N for
a same-rank matroid relaxation (every M-independent set is N-independent).
The [laminar solver](../heaps/DIRECT.md) gives the greedy basis H of the quota
relaxation in linear comparisons. The root quota ensures equal rank.

1. If H is independent in M, return H.
2. Find the first x in cheap-to-expensive order on H for which the prefix
   through x is dependent in M. Let I be the labels of H strictly before x.
3. Find the unique circuit C in I + x and its closure F in M. Output
   C minus x as winners, discard the rest of F and continue on M/F.

Step 2 does not sort H. Keep an independent prefix as context and select
the median of the remaining candidates by deterministic linear selection.
Test the context with the cheaper half added, then with the median added.
These two tests either identify x or leave at most half the candidates,
updating the context when going right. The comparison costs sum geometrically.
Step 3 uses no comparisons. For instance, the circuit consists of exactly
those labels whose removal makes the dependent prefix independent.

**Why the winners are final.** For every cheap prefix P of the *whole*
order, the relaxed count is r_N(P), at least r_M(P). Strictly before x,
H intersected with P is independent in M. Its size is therefore at most
r_M(P) as well. Equality on every such prefix gives identical decisions
by successive differences, even for labels outside H. In particular I is
contained in G.

Now C minus x is a basis of F contained in G. Hence

    G ∩ F = C − {x}.

The remaining winners are exactly the greedy basis of M/F, since every
basis there lifts by adjoining this fixed basis of F. Only one recursive
call is needed. This also handles a singleton loop circuit. The flat F is
cyclic because each circuit element is spanned by the others and every
additional element is spanned by C. It is proper since

    r_M(F) = |C| − 1 < |H| = r_M(E).

H violates the quota on F, so this quota was missing.

## Counting passes

In the laminar case keep the quotas on supersets A of F, replacing A by
A minus F with capacity r_M(A) − r_M(F). These are actual ranks in M/F
and the family is still laminar.

Every cyclic flat X of M/F lifts to a cyclic flat F ∪ X of M. Flatness and
the absence of coloops among labels of X follow from the contraction rank
formula. No label of F can become a coloop on enlarging F. If X was missing
then its lift was missing as well, since a quota on the lift would survive.
Each failure therefore strictly enlarges the cumulative contracted set K
along one chain of originally omitted cyclic flats. Each such K is tight
in the original optimum. At most h failures and one successful pass prove
the theorem.

**More generally**, let N be any same-rank relaxation with a linear
comparison algorithm on its minors. Count only proper cyclic flats where
r_N exceeds r_M. The same bound holds with this possibly smaller height.
After a failure put B = C minus x. In N contract B and delete F minus B.
Every independent set of M/F extends by B in M, hence in N, so the new
matroid is a relaxation. Its rank is at most r_N(E) − |B|, giving equality
by the relaxation property. For X outside F,

    r_newN(X) = r_N(B ∪ X) − |B| ≤ r_N(F ∪ X) − r_M(F).

A strict rank gap in the minor forces a strict gap on the lift. At the
failure itself N contains the independent set C, forcing that gap on F.
Contracting all of F in N would lose too much rank.

## When the omissions form an antichain

There is even a way to locate the split without the median search. H can
violate at most one cyclic flat. Suppose it violates two, A and B. Their
join, the closure of their union, is cyclic and strictly larger than either,
so the union satisfies its rank bound. Their intersection T is flat. Remove
its restriction coloops to get a cyclic flat D (the removed labels are
not spanned by D, and labels outside T are not spanned by T). D lies
strictly below both and satisfies its bound. Adding back the coloops gives
the bound on T since each adds one rank. Now

    |H ∩ A| + |H ∩ B| ≤ r(A ∪ B) + r(T) ≤ r(A) + r(B),

a contradiction. Enumerate the unique violated flat if H is dependent.
It is the first-failure flat, so G is tight there. Solve the restriction
and contraction separately. Both have all cyclic flats available from the
inherited quotas, with the root added. For the restriction this uses that
a flat of the restriction to a flat is itself flat. This version trades
selection for two disjoint laminar solves.

## A crossing example with large nullity

Take rank 2m for m ≥ 3, two sets A,B of size 2m meeting in one label,
and 2m additional labels outside both. Impose quotas m+1 on A and B
and 2m overall. This defines a matroid. An independent set below full
size cannot saturate both local quotas, since that takes at least 2m+1
labels. A larger independent set supplies an augmenting label outside
the single saturated set if there is one.

The only nonempty proper cyclic flats are A and B. Indeed each local
set is a uniform restriction of rank m+1 and is flat (a basis there
can be extended by any outside label). Every nonspanning circuit must
violate a local quota and so spans that entire local set. Their union
has full rank, by choosing m private labels from each. A proper cyclic
flat can thus contain circuits from only one side. Omitting both quotas
costs at most one failure even when the cheapest 2m labels are A, giving
nullity m−1 in the relaxed answer.

## The unresolved choice

A sharper unweighted strategy can choose a fresh laminar family at each
minor. Charge the current size, then let an adversary choose any uncovered
proper flat spanned by a circuit of the current minor and continue on its
contraction. With no such move the pass succeeds. Minimising the worst
sum of sizes gives a sufficient comparison bound up to a constant. One
can also separate direct sums and choose the dual at each call, reversing
the order and complementing the answer. The proof gives no universal
linear bound on this game. Even a poor choice on parallel pairs can lead
to one failure per pair, while including the pair quotas solves them at once.

## Checks

[Lean](../../LinearMatroid/CyclicSplit.lean) proves prefix agreement, cyclicity
given the closure rank and membership properties, lifting, rank-gap
inheritance and the final counting inequality for uniqueness. The algorithm,
its comparison recurrence and the remaining matroid arguments above are
paper proofs. Run `python3 -B scripts/check_cyclic_split.py` for small binary
instances and every order on the Vámos matroid. The test simulates sorted
greedy, checks the exact winners and recursion depth, and independently
solves the restriction as a cross-check. It does not measure comparisons.
