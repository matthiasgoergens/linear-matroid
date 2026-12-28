# Test a proposed survivor set with a constant number of unweighted bases

[Many partners](MANY_PARTNERS.md) found exchange witnesses somewhere
among exponentially many restrictions, using two price orders. We can
work with a constant number of random restrictions and **one proposed
set Z**. No proposed order is needed. This gives a linear-comparison
test and a stronger necessary condition for the limiting paid endpoint.

## What to compute

Fix an n-label matroid, n ≥ 1. The actual order Q is cheap first with
public tie breaking. For a sample S write J for the greedy basis in Q.
A hidden set L is a good rule if J is usually close to S ∩ L.

Take k independent fair product samples. For each S compute a basis G
of S by taking Z first in a fixed public order, then everything else.
Only independence tests are needed. Propose all comparisons

    u before v,    u ∈ G ∩ Z,   v ∈ S − (G ∪ Z),   G − u + v a basis.

Take the union over the k samples, coalescing repeated pairs. Write H
for the graph of proposals reversed by Q. We can find a vertex cover
of H within factor 1+ε in expectation using expected O_ε(n) weight
comparisons by [pivot descent](../certificates/PIVOT_DESCENT.md), without listing H.
The number of proposals affects uncharged work.

For a list of samples use bars for empirical means and put

    m = mean |(S ∩ L) − J|,     f = mean |J − L|,
    g = mean |G − Z| = mean (r(S) − r(S ∩ Z)).

Only g needs computing. For a fixed order and L, the expectations
of m and f are half the corresponding filter errors by the own-coin
identity. The proposal pays only a rank deficit, regardless of whether
it is the survivor set of any order.

## A simultaneous guarantee

Fix t ≥ 1 integral and δ > 0. Take k sufficiently large depending
only on t,δ. Except with probability at most exp(−n), the following
holds **simultaneously for every Z,L,Q**, even chosen after the samples.
Put X = Z − L, Y = L − Z, W = Z ∩ L and x,y,w their sizes. Inside
H[X,Y] there are t edge-disjoint matchings of average size at least

    y − 2m − 2^(t+1)(f+g) − δn.                               (1)

These are empirical errors. We do not claim uniform convergence of
the errors to their population values. We can make the exceptional
probability exp(−cn) for any fixed c by increasing k. The basis rule
can be any fixed function of Z and the current sample with the
specified rank guarantee.

In particular if C covers H except for l edges then

    y ≤ |C ∩ (Z △ L)| + l/t + 2m + 2^(t+1)(f+g) + δn.         (2)

Indeed each vertex in the disagreement set can pay at most once per
matching. The restriction to this intersection matters below.

## A single cut and a single draw

Fix A ⊆ X, B ⊆ Y of sizes a,b. Let U = S ∩ ((Z ∪ L) − (A ∪ B)).
Contract U and greedily scan S ∩ B in Q, obtaining R. This uses no
coins in A. Comparing r(U ∪ (S ∩ B)) with the J winners in W and B,
then subtracting r(U) ≤ |U|, gives

    |R| ≥ |S ∩ B| − |S ∩ (X − A)| − |(S ∩ L) − J|.            (3)

Now contract D = U ∪ (G − Z) ∪ (J − L) and scan all S in Q.
The resulting R' is contained in J by adding predecessors. It is
contained in B since all other J winners are contracted. Removing
predecessors gives R' ⊆ R. Subtracting the two rank increments gives

    |R − R'| ≤ |G − Z| + |J − L|.

Each v in R' has a reversed proposal from a sampled u in A.
Indeed v is outside G, and its fundamental support at G must have
a member outside D later in Q or the contracted scan would reject v.
Such a member lies in A. Here G need not be optimal for Q or for
any given price order. This proof also explains why labels outside
both Z and L can stay in the sample.

In round i call an edge old if already reversed in this rectangle
on a previous draw. Let Nᵢ count v in Rᵢ seeing no sampled old
neighbour. Each such v surviving into R' supplies a new edge. Thus

    Σ Nᵢ ≤ k(f+g) + |H[A,B]|.                                 (4)

## Why a cut chosen in hindsight still works

Use the flow network with source and sink capacities t and unit
edge capacities from [four partners](FOUR_PARTNERS.md#combining-cuts).
A minimum cut minimises t(x−a)+t(y−b)+|H[A,B]|. Inside its rectangle
all degrees are at most t, since removing a vertex costs t on the
boundary. In particular the last term in (4) is at most tn.

For η > 0 we claim that with high probability every such bounded
degree rectangle satisfies

    Σ Nᵢ ≥ 2^(−t) Σ |Rᵢ| − ηkn.                               (5)

For fixed sets and order this resembles an ordinary conditional
expectation estimate. The subtlety is that the order can itself
depend on all the A coins. A union bound over n! orders would lose
the constant sample count. Instead use two short descriptions.

Fix Z,L,A,B and expose every coin outside A. First specify the
entire table of Rᵢ by the total number of appearances of each label,
at most (k+1)^n possibilities. The rows are optimal bases of known
minors in a common order. Any feasible table with those totals has
the same sum of Q positions and must agree row by row by uniqueness.
This is the [scan totals argument](../entropy/SPARSE_PROJECTIONS.md#1-compress-the-changes-to-a-basis).

Second specify, for each vertex, the round numbers when its incident
edges first appear as reversed proposals in the rectangle, with
multiplicity. There are at most t entries per vertex. Padding with
zero and sorting gives at most (k+1)^(tn) descriptions. This suffices
to **reconstruct the old graph online**. At the end of a round we know
G from Z and that sample. On this round's proposals excluding the old
reversals we have the degrees of the newly reversed edges at both ends.
These determine the new subset. The sum over selected edges of
Q-position(u) minus Q-position(v) depends only on those degrees.
The set of all positive differences uniquely maximises this sum.
No knowledge of Q is required to decode by enumeration. Discard
inconsistent transitions by resetting the graph to empty, enforcing
the degree cap even on fictitious histories.

For each fixed description, before round i the old graph is now a
function only of past A coins. Conditional on those coins, each v in
the fixed Rᵢ avoids sampled old neighbours with probability at least
2^(−t). Changing one current A bit changes Nᵢ by at most t since the
other side also has bounded degree. The bounded differences exponential
moment estimate applied within each round and iterated over the rounds
gives failure probability at most exp(−2η²kn/t²). Explicitly, for λ > 0
the conditional moment of exp(λ(2^(−t)|Rᵢ|−Nᵢ)) is at most
exp(λ²nt²/8) by revealing the bits successively and using Hoeffding's
lemma. Multiply the bounds and optimise λ. This centres each round
separately, so future graph changes do not enter the Lipschitz bound.

Union bound over the two descriptions and at most 16^n choices of
sets. The resulting probability is at most

    [16 (k+1)^(t+1) exp(−2η²k/t²)]^n.

Also the sample counts of every subset average to within ηn of
half its size except with probability at most 2·2^n exp(−2η²kn)
by bounded differences. Both bounds can be made arbitrarily small
exponentially in n by choosing k large.

Average (3), combine (4) and (5), and use the degree bound to obtain

    b − (x−a) ≤ 2m + 4ηn + 2^(t+1)(f+g+ηn+tn/k).

Choose η small and then k large to absorb the extra terms into δn.
The minimum cut divided by t is at least (x−a)+(y−b). Integral flow
and bipartite edge colouring now give (1).

## Turn the cover into a prediction

**Flip the guess at each covered label.** The new prediction Z △ C
has at most

    |C| + |Z| − |L| + 2l/t + 4m + 2^(t+2)(f+g) + 2δn          (6)

wrong bits against L. Indeed the exact number is

    x + y + |C| − 2 |C ∩ (Z △ L)|.

Substitute (2) and x−y = |Z|−|L|. This works on each successful
list of masks, even for a cover selected after seeing the comparisons.
The output need not be independent. No orientation of the matching
or classification of the covered vertices is needed.

There is a useful unsampled version for **every** matroid. Start
with any basis Z and use all its fundamental exchanges as proposals.
If L is the true optimum, the
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
with an order putting Z first gives y disjoint active edges inside
the disagreement set. So flipping a full cover makes at most |C|
bit errors. The sampled result extends this prediction rule to a
hidden survivor set, and allows a linear number of uncovered edges.

For example, to compete with a cover of size s leaving at most cn
active edges uncovered, retain proposals independently at a fixed
rate p and use pivot descent with accuracy α on them. Conditional
on H, the expected size of the returned cover C is at most
(1+α)(s+pcn). Cover the surviving exceptions separately to see this.
On the full H the expected number l of edges missed by C is at most
(n ln 2 + 2)/p. For each fixed vertex set missing j edges the chance
of covering the thinned graph is at most exp(−pj). Union bound over
2^n sets and integrate the tail.

Consequently on any sequence of fixed inputs with expected m+f+g
and expected absolute size difference o(n), for any fixed c and
accuracy ε > 0 we can attain

    E |(Z △ C) △ L| ≤ E s + εn

for sufficiently large n in expected linear comparisons. Choose
α,p small, then t large, δ small and finally k large. Here s is
measured on the full proposal graph for that k. The small-error
assumptions must hold at that sample count. The exceptional event
costs at most n errors. For a fresh fair sample the predicted
survivors also predict greedy membership inside the sample, with
at most half this many errors in expectation plus the fresh
sample's own prediction error against L.

## An obstruction that can be tested with comparisons

At the [limiting paid endpoint](MASK_BOUNDARY.md#implications-for-the-arbitrary-matroid-problem)
let L be fair-mask majority survival. Its expected filter errors
are o(n). Take the masks independently of Q. Choose any Z of size at most n/2 by a
linear-cost experiment with E g = o(n). Such proposals exist for
the hard prior. For instance minimise g over sets of size at most
n/2, by free search. The hidden L itself has expected size deviation
o(n) from n/2 and g(L) ≤ f. Trimming its excess costs at most that
deviation. No order or prior is required to minimise g.

For any fixed c ≥ 0 and ε > 0 one can choose a **constant** k so
that the expected fewest vertices covering H except for cn edges
is at least (1/2−ε)n for sufficiently large instances. The parameters
are chosen before the experiment. This concerns the limiting endpoint
only, whose existence has not been shown.

Indeed the endpoint marginal property holds after the entire
linear-cost experiment. Any prediction of L, including Z △ C,
must have at least n/2 − o(n) expected errors. Apply (6) with the
thinning just described and accuracy ε/2. The size difference
need only satisfy E(|Z|−|L|) ≤ o(n) for this direction. The
upper bound on proposal size matters. Taking Z to be everything
would give no edges at all.

In short, a proposal of size at most half with small rank deficit
whose active graph admits a noticeably cheaper cover, even ignoring
a linear number of exceptions, would rule out this endpoint.
A universal way of producing such a proposal is still missing.
This test does not itself optimise an arbitrary matroid.

## Checks

[Lean](../../LinearMatroid/SampledPartners.lean) proves the single-round
charge underlying (4), the local degree bound, the cut and cover
arithmetic and the bitwise prediction bound. The [contraction lemmas](../../LinearMatroid/ManyPartners.lean)
supply the rank arguments. The coding, concentration, flow and
endpoint deductions are written proofs. Run
`python3 -B scripts/check_sampled_partners.py` for 1,283,072 cut/sample checks
on 340 binary matrix and order pairs.
