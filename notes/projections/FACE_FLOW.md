# What do paired comparisons buy?

[Directed rounding](DIRECTED_ROUNDING.md) preserves the weighted Hall score at every step while turning any fractional basis into an ordinary basis.

[A staircase with one spare place](PAIR_SLACK.md) defeats both scores for every proposal reversible about the uniform half basis. Using the observed direction solves that example.

Suppose we have a fractional basis v, close to uniform. Choose m
disjoint pairs and compare each pair. Shift λ units of mass in every
pair from its dearer member to its cheaper one. We must check that
the resulting vector c is feasible **simultaneously**. The comparisons
may be chosen adaptively.

How useful was this? The answer for one precise score is

    λ times the minimum number of disjoint paths covering the pairs.

Long paths are bad. The paths live in a graph of remaining opportunities
to move mass downhill. We can get within εn of this score in expected
linear comparisons without learning the paths. Below we also give a
stronger test for arbitrary fractional bases, including unmoved labels.

## Score of a set of moves

Use [the fractional face construction](FACE_SURPLUS.md). For a feasible
fractional basis c, draw x → y when y is cheaper and c permits a tiny
transfer from x to y. The relation is transitive because every tight
set containing y must contain x. A closed set contains all successors
of its members. Let k be rank in the matroid of bases saturating all
tight sets of c. Write ρ for the original rank fraction.

For any starting fractional basis v define the score

    F(v,c) = max over closed Q of c(Q) − v(Q).

Every such Q yields a contraction and certified deletions with profit

    k(Q) − ρ|Q| ≥ c(Q) − v(Q) − Σ_x max(ρ−v_x,0).

The [power test](../prediction/POWER_SURPLUS.md) therefore needs only a
positive linear expected score if the initial deficit is sufficiently
small. Concretely, for fixed δ in (0,1), restrict to ½ ≤ ρ ≤ 0.76
and r(X) ≥ (ρ−δ/8)|X| everywhere. Start v at or above ρ−δ/8
coordinatewise as in [the sample reduction](FACE_SURPLUS.md#why-the-sample-target-works).
Producing feasible c with E F(v,c) ≥ δn on those inputs in expected
O(n) comparisons suffices. Take exponent h ≥ 8/δ and b ≥ 100h,
allowing δn/8 each for the deficit, price discount and score search.

In general put positive changes on the left and negative changes on
the right, with capacities given by their absolute magnitudes. Join
a left label to a right label for each arrow. Then

    F(v,c) = total positive change − maximum flow.

Indeed for left subset Z let P be all its successors. The closure
Z ∪ P pays only for negative changes in P. Conversely for any closed
Q take all its positives as Z. This is exactly the capacitated Hall
formula, by the bipartite min-cut theorem. The flow is an accounting
device. It need not be a simultaneously feasible movement in the
matroid.

## Paths and the worst completion of the pair outcomes

Write lᵢ,hᵢ for the cheap and dear members. Draw a possible link
i → j for distinct pairs if c permits a tiny transfer from lᵢ to hⱼ.
Keep the link if hⱼ is cheaper than lᵢ. The kept links form a DAG,
since lⱼ is cheaper still. With the pair moves above all capacities
are λ, so F/λ is m minus the maximum matching size between copies
of the pairs. Matching edges concatenate into disjoint paths since
there are no cycles. Conversely the edges of any partition into paths
give a matching. Include singleton paths.

**Exact adversary.** Suppose the only comparisons so far are the
disjoint pairs, and fix their outcomes. The minimum of F/λ over
all compatible orders is exactly the minimum number of disjoint
simple paths covering the **possible** link graph, even if it has
cycles. Every kept path is possible. Conversely take a best public
path partition. For each path put its pairs in reverse path order,
each cheap endpoint immediately before its dear endpoint. Concatenate
the paths and place unpaired labels last. All chosen links are kept.
Further comparisons can only raise this worst-case guarantee if c
and the pairs are held fixed.

For example, take uniform v at density ½, λ = ½ and a full pairing.
On separate rank-one pairs the possible graph is empty, giving n/4.
On the uniform matroid the possible graph is complete and the
worst score is just ½. In both examples c is integral, so this score
is also the best k(Q)−ρ|Q| from this face. On the uniform matroid a
fresh uniform random pairing on any fixed input gives a linear
expected score. Take the cheaper half as Q. Every crossing pair pays
½ and the expected number crossing is n²/(4(n−1)).

For partial pairings simultaneous feasibility for **all** outcomes
has the unweighted test

    r(X) − v(X) ≥ λ times the number of pairs crossing X, for all X.

Maximise the new mass in X over independent orientations. Total mass
is unchanged and complement constraints enforce nonnegativity.
The algorithm may instead check feasibility just for the realised
orientation, falling back to v on failure.

## A stronger weighted Hall test

The score above ignores unchanged labels. We can charge for them too.
This test needs no initial v. For every label put

    b_x = min(c_x, 1−ρ),       a_x = min(1−c_x, ρ).

Use all labels as both donors and recipients, with capacities b and a
respectively. Let P(Z) be all successors of Z. We can always realise
profit at least

    H(c) = max_Z [b(Z) − a(P(Z))] = b(E) − maximum flow.

In particular H is at least F for uniform v, by taking Z equal to a
closed set and using b_x−a_x = c_x−ρ. It also dominates the earlier
width bound with the coordinate penalty. For an antichain Z its
successors are disjoint from Z. Enlarge Z to Z ∪ P(Z) without changing
its successors. Each original member earns at least
1−ρ−max(ρ−c_x,0) when ρ ≥ ½, and each successor costs at most its
coordinate deficit.

**Proof.** For arbitrary Z put P = P(Z), A = Z−P. P is closed, A is
an antichain and adjoining any subset of A keeps P closed. Split
A into I, the labels raising k over P, and J, the other labels.
As in [face width](FACE_WIDTH.md), these increments are independent
across A. Put Q = P ∪ I. Then

    k(Q) − ρ|Q| = k(P ∪ J) − ρ|P| + (1−ρ)|I|
                ≥ c(P) − ρ|P| + c(J) + (1−ρ)|I|
                ≥ b(P) − a(P) + b(J) + b(I)
                ≥ b(Z) − a(P).

For integral c this bound is exact since k(Q)=c(Q) and a closed Q
can itself be used as Z. For fractional c the rounding can be
important. On disjoint parallel pairs with c=v uniform, F is zero
but H is n/4.

**Sample version.** Use Z inside any sample S and charge only
recipients inside S. In the proof retain the term b(P−S)−a(P−S)
instead of discarding b(P−S). Thus the only extra loss is at most
the total coordinate deficit outside S. An exact sample has no
internal arrows and earns at least (1−ρ)c(S) before that loss.

For a strict separation from the unweighted deletion test, take a
uniform matroid of density ¾ and a sample of size s divisible by four.
Start uniformly and set sampled coordinates to one on the cheapest
half and dearest quarter **of the sample**, zero on the remaining
quarter. All improving sample arrows form a complete bipartite graph
from the dearest quarter to the empty quarter. Deleting labels to hit
them needs s/4, exactly the zero-margin threshold of the earlier
sample bound. Covering the donors costs just s/16 from a budget
3s/16. The guaranteed profit is s/8.

## Comparison cost and scope

For either flow computation round capacities **up** to multiples of
1/D, D = ⌈8/ε⌉ for 0 < ε ≤ 1. Make that many unit copies after
scaling by D, with all corresponding edges. Comparisons on copies
use the original keys. Apply [near-minimum bipartite cover](../certificates/PIVOT_DESCENT.md)
with relative error ε/4. A cover gives an original cover by taking
vertices all of whose copies are covered. Zero-capacity vertices
are free. Rounding adds at most 2n/D to the optimal cost. The rounded
optimum is at most n by taking one side, so expected excess is at
most εn. Take the uncovered donors as Z and find all successors by
one batch of shared maxima. For F take only positive-change donors.
The cover contains every charged successor. Thus the constructions
attain the stated scores up to εn in expectation, with sound
deletions on every run, for expected O_ε(n) comparisons. The choices
of c and v can depend on previous comparisons.

The open problem is finding a design or other feasible c with linear
expected gain in the hard density window. The path formula is exact
for the movement score, not an upper bound on arbitrary algorithms.

[Lean](../../LinearMatroid/FaceFlow.lean) checks the antichain and
closure construction, capacity inequalities, aggregate Hall bound,
price descent and pair profit arithmetic. The flow, matching and
algorithmic reductions are written proofs. The [finite check](../../scripts/check_face_flow.py)
tests all 14,976 donor cuts on feasible quarter-grid points of the
68 labelled four-element matroids and the worst-completion formula
on all 4,096 loopless directed graphs on four pairs.
