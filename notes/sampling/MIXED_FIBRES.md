# Which mixed samples give the same greedy answer?

[Reopening the pilot](BLOCKED_EDGES.md) permits arbitrary additions
combined with any subset of a random constant fraction of withdrawals.

For ordinary restriction sampling the [samples giving the same
answer](FILTER_LAW.md#count-the-fibres-of-sampled-greedy) form a Boolean
interval. Allow both contraction and deletion and the optional labels
instead form **all independent sets of a bipartite graph**. The graph
also measures exactly how much we save by moving two filters in
[thinned repair](../repair/THINNED_SQUARE.md).

Fix any matroid, strict cheap-first order and prediction B. B can have
any size and dependencies. On sample S contract B − S, delete everything
else outside S and run greedy on S. Let J be the sampled labels where
greedy disagrees with B. Call them surprises. The completed answer
A = B △ J comprises the contractions and the sampled winners.

## The fibre theorem

Propose J and form A before choosing S. Make the following graph.

* Inside A admit y precisely when deleting y lowers the rank of A.
* Outside A admit x precisely when A spans x.
* Join admitted x and y when x is cheaper and A − y fails to span x.

**The samples giving J are exactly the graph independent sets containing
J**, with every unadmitted label forbidden. In particular, J is possible
if and only if J itself works as a sample.

Indeed J must be sampled. Hence C = B − S = A − S. The proposed winners
W = A ∩ S must all raise rank over C in succession. Equivalently each
is a coloop in A. Necessity follows by moving any one of the independent
gains to the end, and sufficiency by diminishing returns.

A proposed loser x must be spanned by C and the cheaper members of W.
This implies admission of x and excludes all sampled neighbours.
Conversely, start with A spanning x. Remove the more expensive members
of W one by one. For each such y, even A − y spans x. Thus y lies
outside the closure of (A − y) ∪ {x}. If removing y from the current
set lost x from its span, exchange would contradict this last fact.
This proves the required prefix test. Skipped losers never affect
subsequent spans, so all decisions follow.

For possible J remove J, its neighbours and the unadmitted labels.
Call the remaining graph H, and the forced absences F. Then S = J ∪ Z
where Z ranges over the independent sets of H. In the restriction case
B is empty, so every admitted member of A is mandatory and H is edgeless.
For a wrong prediction on a parallel pair H can already be a single edge
when J is empty. Each singleton works and the pair fails.

## The two filters are neighbourhood queries

Let D(S) consist of labels that are surprises if individually forced
into the sample, ignoring their own coins. These are exactly the first
filter survivors in [pilot repair](../repair/PILOT_SQUARE.md). Then

    D(S) = J ∪ F ∪ N_H(Z)                                      (1)

with disjoint terms. Indeed a new outsider that loses changes no old
decision. The same holds for a released row that wins, by reversed
dual greedy on the rows and sampled outsiders. Thus an absent label
passes precisely when adding it leaves the fibre. Apply the theorem.

We need never learn all of H. Admission and potential incidences
before comparing prices are unweighted. To find neighbours of a
specified subset on one shore, use one [set extrema](../../THEORY.md#verification-and-sampling)
batch on its possible neighbours across the graph, then compare each
extremum to its query label. This takes expected linear comparisons.
In particular F is available by querying J on both shores.

With independent sample rate p strictly between zero and one, set
λ = p/(1−p). Given J, the probability of Z is proportional to λ^|Z|
on independent sets of H, the hard-core distribution. This gives a
way to redraw part of a solved sample without another recursive call.
Hold one shore fixed and resample the other with independent p coins
on all vertices having no selected neighbour. This is exactly the
conditional distribution. Any fixed schedule of such updates preserves
the law starting from the original sample. Each costs expected O(n)
comparisons. The new answer is read off from A. There is no claim of
independence from the old sample or fast mixing.

## Filter after thinning

In the [three requests](../repair/THINNED_SQUARE.md#one-round-with-three-exact-requests)
keep all J and thin Z to Z′. Use the same two side problems as before.
The pilot on J ∪ Z′ needs no new solve by the fibre theorem. Apply
the first two filters **there**, immediately before releasing all
rows in one problem and restoring all outsiders in the other.
The ordinary filter proof applies with this smaller pilot. The paid
labels are D(J ∪ Z′) across the two orientations, plus Z′ on the
opposite sides. Compared with filtering before thinning this saves

    g = |N_H(Z) − N_H(Z′)|

pointwise, with identical completed side answers. All saved labels
were absent from the original pilot. Thus this saving is disjoint
from [victim savings](../repair/PILOT_SQUARE.md#first-policy--find-victims),
which concern sampled labels. The pointwise statements require no
independence of the edits.

For p = 1/3 and independent retention 1/3 on Z, the original round
inequality for requested size P, residual m and certified errors h becomes

    9 E P + 4 E m ≤ 4n + 32 E h − 9 E g.

Consequently if a fresh expected-linear predictor on each input makes
δ n expected errors and the first round saves σ n in expectation,
**32δ − 9σ ≤ 5 − c** for any uniform c > 0 suffices for exact expected
linear comparisons. Indeed keep only the first saving in the original
telescoping proof. Expected child volume is at most (1−c/9)n.
Neither the predictor nor a uniform positive saving is established.

## An exact formula using only unblocked vertices

Let q be the independent probability of dropping each optional sampled
label. Write I = V(H) − (Z ∪ N_H(Z)) for the absent vertices still
available individually. Write d_T(v) for the number of neighbours in T.
Conditional on J,

    E g = E Σ_{v ∈ N_H(Z)} q^d_Z(v)
        = E Σ_{v ∈ I} ((1 + λq)^d_I(v) − 1)
        ≥ 2λq E |edges of H[I]|.

The first formula asks whether all blockers disappear. For the second,
mark a blocked vertex v and remove all h ≥ 1 selected neighbours.
Now v and the removed vertices are available. Conversely, from any
independent set with v available, choose h available neighbours and
insert them together. They lie on the same shore. These operations
are inverse, and insertion multiplies the weight by λ^h. Summing
the binomial expansion proves the equality. The linear term gives
the inequality. At the repair rates each expected edge among available
vertices pays at least 2/3 of a label. Equivalently, if the saving
is small, few pairs of individually safe additions conflict on average.

For a direct sum of wrong parallel pairs each endpoint is saved when
absent with its mate present and dropped, of probability
(1−p)pq = 4/27 at the repair rates. On a correct basis prediction
there are no improving edges and the saving vanishes.

## List all conflicts between individually safe additions

**Theorem.** For every fixed order and prediction, after solving one
independent rate-p pilot we can list every pair of absent labels that
are safe to add individually but change J when added together. The
additional expected comparison cost is O(n/p), even conditional on
any feasible J. In particular it is linear for constant p. The bound
averages over the pilot given J and over the extrema algorithm's coins.
It does not hold by this argument conditional on the entire sample.

First obtain I by (1). The desired pairs are precisely the edges of
H[I]. Let b₁ count vertices with exactly one selected neighbour in H.
Taking just the coefficient of q in the counting argument gives

    2λ E[|edges of H[I]| | J] = E[b₁ | J] ≤ n.

For clarity, mark an oriented edge v,w in I and insert w. Then v has
exactly one selected neighbour. Removing that unique neighbour inverts
the operation. The probability ratio is λ.

To turn a small expected output into a small comparison bound, consider
any public bipartite graph with m active edges, where an edge is active
if the left key beats the right key. List them in expected O(n+m)
comparisons as follows.

1. On **both** shores, ask every remaining vertex for its best remaining
   public neighbour by batched extrema. Compare the keys to test activity.
2. Permanently discard vertices with no active neighbour. Report the
   union of the active answers and remove those edges from the public
   graph. Repeat until empty.

Every vertex retained for the next pass is incident to a newly reported
edge, so the next pass charges at most twice the previous output size
in vertices. This pays for shrinking the key universe as well as the
query family. Each pass has expected cost linear in its current number
of vertices with fresh coins. Apply this to the unweighted possible
incidences on I. This proves the theorem.

**Consequence.** With no further comparisons choose a minimum vertex
cover K of the listed graph. Adding I − K to S gives a largest superset
of S with the same surprises. In fact we can now decide every subset
of I for compatibility with S. We also know that the completed answer
A differs from the full optimum on at most

    2 (|D(S) − J| + |K|)

labels. Indeed the remaining forced labels are exactly the blocked or
forbidden absences and K. Release them one by one. Each release changes
at most its own bit and one other by ordinary insertion or its reversed
dual. This does not certify the individual bits of A on the full input.
The bound can be vacuous when many vertices were already blocked.

## Checks

[Lean](../../LinearMatroid/SampleFibre.lean) proves the rank and greedy
equivalence in the fibre theorem with C = A − S. Substituting B △ J
and requiring J ⊆ S gives the stated interpretation. Lean also checks both inverse operations for the
unique-blocker count. The probability and algorithmic consequences are written proofs.
[Enumeration](../../scripts/check_mixed_fibres.py) checks both directions,
(1) and every coefficient of the thinning identity on all predictions
and samples of 256 four-column binary presentations, Fano and Vámos.
[Side solves](../../scripts/check_thinned_square.py) check both versions
of the filters and the pointwise saving on 48,357 weighted outcomes.
