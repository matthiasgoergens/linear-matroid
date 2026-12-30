# Merge before lifting to a genuine basis

[Following a walk of proposals](MERGE_WALK.md) bounds all actual changes and the total scan cost on any one compatible order by the walk length. Confirmations remain uncharged.

The [distance formula](MERGE_DISTANCE.md) can overcharge by an
arbitrarily large factor, even after choosing the better direction.
We can retain the progress of every previous comparison while
temporarily accepting a dependent answer. The improvement can be
from q comparisons to one, and we can measure the new bound by
scanning ordinary price prefixes.

Let P be the known order, cheaper first. Write D(I) for |D ∩ I|.
Allow any rank-sized set D such that D(I) ≤ r(I) on every ideal I.
Call this a virtual basis. These are precisely the bases of the
[ideal extension](../ideals/IDEAL_PAIRS.md) J with rank

    j(S) = min over ideals I of r(I) + |S − I|.

After more comparisons the old virtual bases are still valid, since
there are fewer ideals. At any time we can [lift](../ideals/IDEAL_GAP.md)
a virtual basis to an actual basis with at least its counts on every
remaining ideal, without comparing any prices. This is the independent
representatives theorem with a ticket on each chosen label, assignable
to any weakly earlier label. The downward closure of any group of
tickets has enough rank. Lifting at the end lets us keep using J
throughout a sequence of merges.

## One-order formula

Given virtual bases D and C and an integer tolerance t ≥ 0, define

    L = min |E − D| over virtual bases E with E(I) ≥ C(I)−t
        on every ideal I.

Choose such an E for free and [merge](PRICE_MERGE.md) D with E in J.
This takes L comparisons. The result retains all counts of D and
achieves at least C(I)−t on every remaining ideal. In a stream one
may choose t separately for every incoming proposal. The losses
**do not add** for earlier proposals because D is always preserved.

**Theorem.** For each compatible order start z = 0 and scan its
nonempty prefixes I. At each step clamp z into the interval

    [ C(I) − D(I) − t,  r(I) − D(I) ].

Count only upward moves, each of which raises z by one. Then L is
the **maximum** count over compatible orders. This includes the case
of two genuine starting bases. The scan is for analysis. Finding E
uses only unweighted data and the transcript.

For a single order think of z as the surplus E(I)−D(I). The scan
defines a rank-sized set. Indeed at each step the accumulated count
is the old count plus the D bit, clamped between C(I)−t and r(I).
Both boundaries increase by zero or one, so this produces a bit, and
at the end the surplus returns to zero. An upward move buys a label
outside D. No other feasible path starting at zero pays less.
Induct on the remaining steps. Starting at height y instead of z
can save at most max(0,y−z), since for every feasible next height b,
the clamped height a lies between z and b. Hence

    (a−z)₊ + (b−a)₊ = (b−z)₊ ≤ (y−z)₊ + (b−y)₊.

The point requiring proof is that one common public set attains the
worst of these separate costs. Even feasibility in the separate scans
is tested only along their respective orders.

## A disjoint interval certificate

Let K₁ ⊆ I₁ ⊆ K₂ ⊆ I₂ ⊆ ... be ideals. Maximise the sum

    Σᵢ [ C(Iᵢ) − D(Iᵢ) − t − (r(Kᵢ) − D(Kᵢ)) ].               (1)

Allow the empty list. This maximum is L. Each bracket charges a
required surplus increase from Kᵢ to Iᵢ. These stretches are disjoint
and can all be visited by a single linear extension, giving the lower
bound even for the separate scans.

In particular, if C beats D by at most one on any ideal and t = 0,
L just counts the largest number of one-unit gains separated by cuts
where D is tight, all in one compatible order. This applies whenever
D dominates the previous proposal and C differs from it by one swap.
In contrast to [the original test](MERGE_DISTANCE.md#one-change-can-cost-the-full-rank),
we need a genuinely tight intervening prefix. A mixed set of rows and
outsiders that cannot occur as a prefix no longer suffices.

### Proof of the upper bound

Minimise p·e on the base polytope of J with e(I) ≥ g(I) on ideals,
where p is the indicator of the complement of D and g(I)=C(I)−t.
The polytope is nonempty since C is feasible.

Every vertex is integral. The tight upper rank sets are closed under
union and intersection. So are the tight lower ideals by modularity
of g. Adjoin the empty and full sets to the latter family, using
their fixed counts. For each family group labels by identical
membership. Each group has integer total by subtracting the union of
the tight subsets omitting a label from its smallest tight containing
set. Form a bipartite multigraph on the two collections of groups
with a label as an edge between its groups. A cycle would allow both
signs of a sufficiently small alternating perturbation preserving all
tight equations, contradicting extremality. Leaf elimination in the
forest proves integrality. As usual, upper ranks and the full equality
already include the coordinate bounds.

Dualise just the lower constraints. For nonnegative multipliers λ on
ideals put h = Σ λ(I) 1_I. By linear programming duality L equals
the maximum of

    Σ λ(I) g(I) − max over J bases B of (h−p)·1_B.

At an optimum minimise the total multiplier mass, then maximise
Σ λ(I)|I|² at that mass. These extrema exist by finite linear
programming. Two incomparable positive ideals could be replaced in
equal amounts by their intersection and union, leaving both h and
the first sum unchanged but increasing the last objective. Hence
the positive sets form a chain.

Round the nested weights to integer layers by taking floor(h+u)
with one common uniform u in [0,1). Use one multiplier per positive
integer level set. Each original positive ideal has expected
multiplicity equal to its old multiplier, by differencing successive
heights (the empty ideal needs no mass). A maximising greedy basis
for h−p remains maximising after rounding, since p is integral.
Thus the expected objective is unchanged. Take an optimal rounding.
Add one full-set layer to the heights **only for evaluating the
greedy maximum**, subtracting the common rank again. Equivalently,
for the positive levels I₁ ⊇ I₂ ⊇ ... of rounded h, the nonnegative
levels of h−p are Iᵢ₊₁ ∪ (D ∩ Iᵢ) at levels i ≥ 1, plus D ∪ I₁
at level zero. The latter has full J rank because D is a J basis.
Consequently the objective, writing a final empty level, is

    Σᵢ [ g(Iᵢ) − j(Iᵢ₊₁ ∪ (D ∩ Iᵢ)) ].

In the rank formula for that mixed set we may restrict the minimising
ideal K to Iᵢ₊₁ ⊆ K ⊆ Iᵢ. Intersecting with Iᵢ only helps, and
adjoining Iᵢ₊₁ costs at most one rank per missing label while saving
exactly that many penalties. The resulting rank is

    D(Iᵢ) + min_K [ r(K) − D(K) ].

Reverse the levels to get exactly (1). This proves the theorem.

## An unbounded saving in both directions

Fix q ≥ 2. Take the direct sum of rank-one pairs {dᵢ,cᵢ} for
1 ≤ i ≤ q and {vᵢ,tᵢ} for 1 ≤ i < q. The only public constraints are

    vᵢ < dᵢ < cᵢ₊₁ < tᵢ       (1 ≤ i < q).

D takes all d's and all t's. C takes all c's and all t's.
Use zero tolerance. Preparing a **genuine** basis from D dominating
C costs distance q. Consider the order beginning with c₁, then the
displayed four-label chains one after another, then d_q. At the
prefix ending just before each next chain, including before d_q,
the c's seen are c₁ through cᵢ, the d's seen are d₁ through dᵢ₋₁
and all auxiliary pairs seen are complete. C fills the prefix, forcing
a genuine dominating basis to take cᵢ. In reverse the ideal of all
d's and v's alone forces at least q changes from C, since it contains
q members of D and none of C. Both distances are attained.

Instead take E = D − d_q + c₁. This dominates C by the q−1 public
comparisons dᵢ < cᵢ₊₁. It is dependent in the original matroid.
Nevertheless it is a virtual basis. Only an ideal containing c₁ and
omitting d_q could violate the rank. If D were tight there, the
presence of cᵢ would force dᵢ, which for i < q forces vᵢ, hence tᵢ
by tightness, hence cᵢ₊₁. This would force d_q.

Just compare c₁ with d_q and take the earlier one alongside their
common labels. Lift afterwards. One comparison is also necessary.
The ideal {c₁} forces c₁ into any common genuine answer and the
ideal of all labels except c₁ forces it out by D's full count.
Thus no fixed genuine answer works. The q-to-one saving concerns
the previous preparation rule. It is not a lower bound on every
algorithm that outputs a genuine basis.

## Scope and checks

The [earlier hard update](MERGE_DISTANCE.md#one-change-can-cost-the-full-rank)
still forces q comparisons, since lifting would otherwise solve it
more cheaply. An amortised bound over arbitrary proposal walks is open.

[VirtualMerge.lean](../../LinearMatroid/VirtualMerge.lean) proves the
bit step and optimality of the clamped path on one order, plus the
strip arithmetic. The common-set proof, lifting and example above
are mathematical proofs. [Exhaustive checks](../../scripts/check_virtual_merge.py)
compare the virtual minimum, worst scan and disjoint interval maximum
on 70,826 instances with four labels, including dependent virtual
inputs and tolerances zero and one.
