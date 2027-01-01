# The exact worst-case error of three-corner repair

[After the two side answers](../sampling/FILTER_ORDERS.md) the remaining matroid is unrestricted. Its basis diameter can be zero even at large separating connectivity.

Consider a matroid M on E with rank function r. Force C in and D out,
where C and D are disjoint. For the same hidden strict weight order
write G for the minimum basis, and suppose we know the winner sets

* H after contracting C and deleting D,
* K after contracting C alone,
* J after deleting D alone.

Contracted labels are absent from these sets. The
[three-corner forecast](POLAR_REPAIR.md) is

    B = K ∪ (J − H).

It uses K on D and H and uses J elsewhere. Indeed K−D ⊆ H ⊆ J.
It has size r(E) since |K| = r(E)−r(C) and |J|−|H| = r(C).
It need not be a basis.

Define the minimum connectivity separating C and D by

    k = min { r(U) + r(E−U) − r(E) : C ⊆ U ⊆ E−D }.

**Exact error theorem.** Over all weight orders the maximum of
|G−B| is precisely k. Equivalently the maximum number of wrong
membership bits is 2k. This holds for dependent C and arbitrary D.

**Exact recovery.** Given just K and J we can solve the original
problem by two matroid calls on disjoint grounds of rank at most k
each, then one call on at most 2k labels of rank at most k. There
are no further comparisons. Conversely even with all three answers
this task includes arbitrary rank-k optimisation with k extra labels.
Here only comparisons count and selecting a minimum cut is free.
The costs of obtaining the supplied answers are separate.

## Proof of the upper bound

Fix a separating cut U,V with C on U and D on V. Replace K by the
union L of the following two local optima, keeping the true orders.

* On U use the restriction to U with C contracted.
* On V use the restriction to V.

Every winner of K is in L by dropping competitors and, on V,
dropping contractions. There are exactly r(U)+r(V)−r(E) extra
winners. **Every missed winner is one of these extra winners.**
Indeed x in G−B is outside K, and either belongs to D or wins in
H. On V a global winner wins locally. On U it must win in H since
D is on V, so again it wins locally. This proves the bound.

It also gives an explicit list of candidates for the missed winners.
Contract the known K winners in each local problem. Solving what
remains has total rank exactly the cut connectivity. The dual
argument lists false positives using the same cut with shores
exchanged. The forecast complements under duality, since as vectors
B = K + J − H and the corresponding three minor answers complement
on their own grounds.

## Attaining the bound

We include the rank proof of the linking fact usually called Tutte's
linking theorem. There exists a set P outside C and D such that

    r(C+P) + r(D+P) − r(C+D+P) − r(P) ≥ k.                    (1)

Here + denotes union. To see this maintain a contracted set P and a
support T including C,D,P. Require for every pair X,Y containing
C+P and D+P respectively and covering T that

    r(X)+r(Y) ≥ k + r(T)+r(P).

Initially P is empty and T = E. Overlap does not help reduce the
minimum since a separating partition can be obtained by trimming.

For e in T outside C,D,P either delete e from T or add e to P.
If both fail take violating covers A,B for deletion and X,Y for
contraction. Then A+X,B∩Y and A∩X,B+Y are both covers for the old
problem because X,Y both contain e. The two old inequalities and
submodularity lower bound r(A)+r(B)+r(X)+r(Y) by twice the old
right side. But the two new right sides sum to at most this much
plus one, while two strict violations save at least two. This is
impossible. At termination use X = C+P and Y = D+P to obtain (1).

Order the labels from cheapest to dearest in blocks

    P, D, C, remainder.

The number of winners in D in the full scan is r(D+P)−r(P).
In K it is r(C+D+P)−r(C+P). The difference is at least k by
(1). Since B uses K on D this attains the bound.

Swapping the C and D blocks preserves all three auxiliary answers.
It removes k winners from D and adds k in C. By the triangle
inequality any decoder seeing only these sets, even one returning
arbitrary masks and using private coins, makes at least k expected
bit errors on one of these orders. This last guarantee is for
decoding without any further comparisons.

## Recovery from the two side answers

The following implementation bypasses H. Fix a minimising U,V.
On V, K∩V is a known subset of G∩V and contains the winners of
M/U. Find the entire optimum of M restricted to V by contracting
the known K∩V first and solving on the remaining labels. The
additional set R has size

    r(V) − |K∩V| ≤ r(V) − (r(E)−r(U)) = k.

It contains every possible extra winner on V. In the reversed
dual on U do the same using U−J as the known subset of dual
winners. Indeed the dual of deletion of D is contraction of D.
This gives a set S of at most k possible extra losers on U.
The two calls use disjoint sets of labels.

Outside R+S all bits are fixed. Contract the fixed winners and
delete the fixed losers. The remaining rank is

    r(E) − |K∩V| − (|J∩U|−|S|) = r(V) − |K∩V| = |R|,

since the dual optimum on U has size |U|−r(E)+r(V).
The final solve therefore has rank at most k and corank at most k.

For example, putting L = (1+log* n) log₂(2+2 log* n), the
[rank-sensitive bound](ROOT_REPAIR.md) gives expected cost

    O(n + L k (1 + log₂ min(L,n/k)))

for k > 0. At k = 0 no further comparisons are needed. In
particular this costs linear comparisons when k = O(n/(L log(2L))).
This estimate covers the additional work after the side solves.

Conversely take any rank-k matroid on D. Add k fresh coloops C
and truncate the direct sum to rank k. Both C and D span,
the only separating cut has connectivity k, and K = H = ∅,
J = C for every order. Put C last in public order. The answer
is exactly the optimum of the original matroid on D and any
comparison involving C is free to simulate. This proves the
claimed reduction even when all auxiliary answers are given.

## Verification

[Lean](../../LinearMatroid/CornerLink.lean) proves the localisation
count, upper bound, deletion-or-contraction lemma, linking theorem,
and existence of an attaining permutation from the rank axioms.
The lower theorem accepts any common lower bound on all separating
cuts, so using a minimum cut in both directions gives equality.
It uses the [reconstruction identity](../../LinearMatroid/PolarRepair.lean)
and [spill identity](../../LinearMatroid/BatchSpill.lean).
The two-order decoder bound and the recovery algorithms are written proofs.
