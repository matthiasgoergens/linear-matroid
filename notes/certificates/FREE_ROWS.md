# When a random minor changes few decisions

Start with any reference basis B and release each label independently
with probability p. In the release set S solve the minor obtained by
contracting B − S and deleting the other unselected labels. Lift its
optimum by adding B − S, obtaining F(S). Use strict increasing weights.
Write k(S) = |F(S) − B| and c = (1−p)/p.

**Sufficient condition for linear comparisons on arbitrary matroids.**
Fix C ≥ 1. For one sufficiently small constant p depending only on C,
suppose that on every input consisting of two supplied disjoint bases
partitioning n = 2q labels we can choose a basis B in expected O(n)
comparisons such that

    E k(S) ≤ C p² n.                                            (1)

The coins of S are fresh. B can be random and need not be supplied.
Then exact minimum bases on arbitrary inputs take expected O(n)
comparisons. No test of (1) is needed. Choosing such a B remains open.

The scale matters. The [two thinnings](../sampling/SHARED_SAMPLE.md) give the
opposite inequality E k ≥ p² E|G − B| for global optimum G. On
disjoint pairs even a completely wrong B can satisfy (1). On a balanced
uniform matroid with the expensive half as B, k is the smaller of two
independent Binomial(q,p) counts, asymptotic to pq in expectation
for fixed p. Thus an arbitrary reference does not suffice.

## A counting lemma with no promise

At F draw an edge b,x when b belongs to F, x does not, x is cheaper
and F−b+x is a basis. The graph changes with S. No edge has both
ends in S, by optimality on the face.

Call a label sensitive when adding it to S changes F. Equivalently it
has an improving neighbour in S. Indeed the old basis remains feasible,
and the only new feasible single exchanges involve the new label.
Absence of improving exchanges characterises optimality in the minor.
We can identify all sensitive labels by set maxima on sampled exchange
partners and the analogous minima, then one comparison per nonempty
set. This costs expected O(n) comparisons by the
[set maxima theorem](../../THEORY.md#verification-and-sampling).

Let X = E − B. Suspend the sensitive members H of X, and retain the
rows R consisting of nonsensitive members of B ∩ F. Let L count the
improving edges from R to outsiders of F outside H. Then

    E |H| = c E k,     E |R| = q − (1+c) E k,
    E L ≤ c E |H| = c² E k.                                   (2)

For the equalities, pair samples missing a given label with those
containing it. Adding a missing label changes F exactly when the
enlarged optimum disagrees with B there. Otherwise the enlarged
optimum was already feasible. The missing sample has c times the
mass. Each enlarged sample has k disagreements on each side.

For the inequality, take any counted edge b,x. Since b has no sampled
improving neighbour, x is unsampled, hence in X. Since x is outside
H, it has no sampled improving neighbour either. Add b to S.
**The basis stays put.** Now x is sensitive and b is its unique
sampled improving neighbour. From the enlarged sample and x alone we
can reconstruct b and the original sample. This injection costs exactly
the mass ratio c. In particular we never condition on an adaptively
chosen graph and assume its edges are independent of the coins.

## How to turn the sparse rows into guesses

Set d = ceil(8C), A = 97^(d+1), δ = 1/(4A). Choose p = 1/(c+1)
with c a positive integer large enough that Cp ≤ δ/2 and p ≤ δ/1000.
By (2), at least g rows of R have at most d improvements outside H,
where, taking g to count all such rows,

    E g ≥ q − Cpn − Cn/(d+1) ≥ n/4,       E |H| ≤ Cpn.

Use the [repeated nomination argument](NOISY.md) on the fundamental
cocircuits at F indexed by R. Begin with D = H. In each of d+1
rounds find the distinct minima W of the nonempty rows after deleting
D, record the score |W| − 96|D| and then add W to D. Return W from
the best round. Each round takes expected O(n) comparisons.

All nominees win in the restriction deleting D by the cocircuit
minimum property. Restoring D displaces at most |D| of them, since
original winners outside D survive deletion and rank cannot rise.
Each of the g rows has nominated its own member by the end, since
each earlier round consumes a cheaper alternative until it does.
If z is the largest score then each update satisfies
|D'| ≤ 97|D| + z. Consequently

    g ≤ A |H| + (A−1) z/96.

Taking expectations gives E z ≥ δq, since A Cp ≤ 1/8. Thus the
returned set satisfies E[|W| − 96|W − G|] ≥ δq. This argument
allows a negative best score on some runs.

## Paying for the exact sample solve

One invocation uses one exact call of expected size pn. This call
must be counted inside the recursion. On an arbitrary size m problem,
[noisy prediction](NOISY.md) uses padded problems of size 2q ≤ 2m
and shrinks the active size by at least δm/4 in expectation per step.
Summed over the prediction pass, expected active sizes are at most
4m/δ. Its sample calls therefore cost at most 8pm/δ in expected
total child size. The pass produces a prediction with expected error
at most m/95. The [three exact repair calls](../repair/PREDICT.md) add at most
233m/240. Together the expected size factor is at most

    233/240 + 8p/δ < 1.

To avoid any assumption that a padded sample is smaller than its
parent, first generate the call tree using mathematical exact answers
and fresh coins at each node. The expected mass at each depth decays
geometrically by conditional expectation. Nonempty nodes have integer
size, so the tree is finite almost surely. Evaluating it in dependency
order gives those same answers. Expected local work in comparisons
is linear in node size, giving the claim.

## Unknown exceptional labels

For example, suppose removing h unknown vertices on either side of the
improving graph at B leaves at most Dn edges. Then

    E[k | B] ≤ ph + p² Dn.

Indeed force the exceptional labels back to B in the sampled problem.
Each such constraint changes the optimum by at most one exchange.
In the remaining problem the distance to the reference is bounded by
the number of sampled improving edges, by [improving cuts](../exchanges/IMPROVING_CUTS.md)
with singleton blocks. This proves (1) with C = D+1 if E h ≤ pn.
The exception set may depend on B and the entire order, before S.
Even the remaining degrees can be unbounded. This extends the
[direct sparse nomination argument](NOMINATION.md) to graphs where
unknown exceptional labels could hide quadratically many improvements.

## Checks and limits

[FreeRows.lean](../../LinearMatroid/FreeRows.lean) proves the biased mass
identity and the per-column summed injection for any sample-dependent
neighbourhood, requiring stability under the particular toggle counted.
The matroid interpretation and recursive reduction above are written
proofs. [scripts/check_free_rows.py](../../scripts/check_free_rows.py) enumerates all samples
on small binary examples, checking sensitivity against independent
greedy solves and all three bounds (2). Here q means |B| in (2),
which does not require two supplied bases.
