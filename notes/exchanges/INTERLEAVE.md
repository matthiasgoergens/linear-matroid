# Inserting matched labels into the scan

The [exterior transfer](EXTERIOR.md) places each removed label before
or after the entire remaining problem. Allowing intermediate positions
can save **linear rank**. There is an exact description of the minimum
charge using two spanning tests per label. At zero charge we can also
choose the retained order by testing a directed graph for cycles.

This is a proof device for [robust matching](DOT_CELLS.md). Once some
labels are matched we want a disagreement bound for the remaining
minors. No weight order needs to be learnt to use the theorem in a proof.

## One side at a time

Use matroids A,B with complementary reference bases X,Y. Retain U
and write I = X ∖ U and J = Y ∖ U. The local matroids on U are

    A' = A / I ∖ J,      B' = B / J ∖ I.

Take any common order σ of U with local greedy answers G,H.
Insert J anywhere into σ to obtain T. Charge

    c(T) = J winners in A / I  +  J losers in B ∖ I

on this same order T. Insert I arbitrarily into T to get a full order
with answers P,Q in A,B respectively. Then

    |G ∖ H| ≤ |P ∖ Q| + c(T).                                      (1)

**Proof.** The U winners in A / I on T are a subset of both G and P.
Their predecessors include those used in both tests. Their count is
|G| minus the first charge, since U spans A / I. The U winners in
B ∖ I on T contain both H and Q ∩ U, since their predecessor sets
are smaller. Their count is |H| plus the second charge, since J is
independent in B. Every member of G ∖ H outside P ∖ Q is accounted
for by one of these differences.

The transposed inequality uses I inserted into σ and ignores the
placement of J. Write γⱼ(σ), γᵢ(σ) for the two minimum charges.
The schedules can be merged by keeping both orders within each gap.
Consequently, if d is the maximum parent symmetric difference,

    |G △ H| ≤ d + γⱼ(σ) + γᵢ(σ).                                  (2)

It suffices to take **one** order maximising the local symmetric
difference. Even the two one-sided inequalities can use different
maximising orders, since the two directional counts have fixed
difference at each level. Restricting both schedules to the two end
gaps gives precisely the four rank charges in [EXTERIOR.md](EXTERIOR.md).

## An exact formula for γ

Put M = A / I and N = B* / I, the dual of B ∖ I. Both have basis
X ∩ U. By greedy duality the charge counts J winners in M going
forward and J winners in N going backward.

Choose disjoint sets E,F ⊆ J. For every y in J ∖ (E ∪ F) require
a cut of σ into an initial part L and remaining part R with

    y spanned by E ∪ L in M,       y spanned by F ∪ R in N.          (3)

Each y can use a different cut. Then **γⱼ(σ) is exactly the minimum
of |E|+|F|** subject to (3). For fixed E,F the admissible gaps for
each unpaid y are an interval, possibly empty, by monotonicity.
In particular checking zero cost takes no search over placements.

For sufficiency, put E first, F last and every other label at any
admissible gap. Only E can win forward among J, and only F can win
backward. Indeed U spans both matroids, so the labels at the far end
of either scan lose.

For necessity, begin with a minimum schedule. Move its forward J
winners E to the front, preserving their order. The forward answer
does not change. Moving winners earlier preserves them, and former
losers outside E only gain predecessors. In the backward scan the
U labels can only lose predecessors, so their number of wins cannot
decrease. Thus the charge is still minimal. No member of E wins
backward since U spans N. Let F be the new backward J winners.
Every other J label loses both ways. The winners preceding it span
it in each scan, and these lie in the two sets of (3) for its gap.
This proves necessity. The formula optimises the charge in (1),
which can strictly exceed the actual loss.

## Where to look for obstructions

Fix the pair G,H realised by some local order. We can change that
order while preserving both answers. On U ∪ J draw all fundamental
arcs from basis members to their possible replacements

* at G in A / I,
* at H ∪ J in B ∖ I.

There is a local order with these answers and γⱼ = 0 **if and only if**
the graph is acyclic. Indeed a topological order makes both displayed
bases greedy. Removing J preserves G and moving J first preserves
H ∪ J. Conversely a zero-charge schedule gives exactly the two
displayed bases by the inclusions in (1). Thus it respects all arcs.

The internal arcs on U alone are acyclic because they are the two
local fundamental graphs on the given answers. J has no internal arcs.
For a fixed σ each y in J therefore fits precisely when all its
incoming neighbours precede all its outgoing neighbours. Equivalently
add every two-step shortcut through J to the internal graph and test
the resulting order constraints. With freedom to change σ, every
obstructing cycle uses J and otherwise only **G △ H**. A common
winner has no incoming arc and a common loser no outgoing arc.

More generally remove a subset K of J hitting every directed cycle,
and take a topological order of the rest. The restricted bases are
G in M ∖ K and H ∪ (J ∖ K) in (B ∖ I) / K. Putting K first
therefore costs at most r_M(K) and putting K last costs at most
r_N(K). In fact partition K into K₁,K₂, placing the former first and
the latter last. Each previously unpaid J label still loses in M and
in reverse N since its previous predecessors there remain. The charge
is at most r_M(K₁)+r_N(K₂). We can apply the two directions separately
to a fixed pair G,H, even if their topological orders differ.

This gives a necessary condition for large amplification. For a
maximising pair G,H, if the local A-only count exceeds the maximum
parent A-only count by t, **every** exterior cycle cover K as above
has rank at least t in each of M,N, even when splitting the payment
between them. The analogous statement holds on I. These are conditions
on the pivoted bases G,H. Using only the original bases can miss them.

## Choosing a removable set

There is a useful shortcut for removing whole matched pairs. Then
|I| = |J|, so the difference of the two basis sizes is unchanged.
For a pair G,H maximising local disagreement, (1) alone gives

    dᵤ ≤ d + 2 γⱼ(σ).

It suffices to make **either** direction cheap. In particular we
do not need compatible zero-cost orders for both directions.

Here is a finite rule starting with any partial target matching.
Start U with the unmatched labels. If a maximising local pair passes
either acyclicity test, set aside the entire exterior at zero cost.
Otherwise pick an obstructing cycle in each direction and return the
matched pairs touching their exterior vertices to U. Repeat. Every
failed round returns at least one pair, and with empty exterior there
is no obstruction. This is a structural test with free unweighted
search. It can return everything, so a separate bound on growth would
be needed for a general reduction. One can stop sooner with a rank
allowance using the cycle covers above.

## A linear separation

Let A = B be binary with X the four unit vectors a,b,c,d. Take Y
to be the basis

    α = a,       β = b+c+d,       e = a+c,       f = a+d.

Keep a,b,α,β. Both local matroids consist of the parallel pairs
(a,α), (b,β). For B this follows by substituting c=d=a after
contracting e,f. Thus every order maximises the local disagreement.

Each end-only direction costs one. In the J direction e,f are
parallel to a in M and to b in N. At least one side pays, and putting
both labels at the same end costs one. In the opposite direction c,d
are parallel to α in B / {e,f} and to β in A* / {e,f}. Again the cost
is one. But in the order a,α,b,β both schedules cost zero by inserting
all exterior labels between α and b. Direct sums give an arbitrary
linear separation. The exterior is matchable by pairing c with e and
d with f, since both pairs are exchanges at both bases.

The fixed-order qualification matters. For example use bit rows
1,2,4,8 for X and 8,9,7,13 for Y in the same naming convention,
and the same exterior. On b,α,a,β both local answers are {a,b}.
Still γⱼ = 1. To lose in A / {c,d}, both e and f must be after a
if neither may win. Then α wins in B ∖ {c,d} because only b precedes
it, forcing some J loss since a wins there too. For cost one put both
immediately before α, after b. Their projected images in A / {c,d} are a+b and a, of rank
one over b. In B both win there, since b,e,f are independent.

## Checks

[Lean](../../LinearMatroid/Interleave.lean) verifies (1) from rank axioms
and the stated spanning and independence conditions, the cycle vertex
claim and the interval placement criterion. The two-span normal form,
graph applications and examples above are written proofs.
[The checker](../../experiments/interleave.py) exhausts schedules and
disjoint seed sets on the examples and 960 ordered binary tests.
