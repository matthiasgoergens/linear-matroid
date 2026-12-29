# One contraction measures prediction error up to the batch gain

[Searching with prices](RESERVE_PRICES.md) chooses both the prediction and the reserve when the remaining two-step comparisons admit a short description.

Let P be the transitive order of comparisons already learned, w the
true strict cheap-first order extending P, G its greedy basis and D
the [maximum independent batch gain](../boundaries/FRONT_EXACT.md).
Give **any** prediction W, possibly dependent or of the wrong size.
We count missed winners m = |G − W|. For a rank-sized prediction
this is half the membership error.

The [triple test](BATCH_COVER.md) insisted on particular fundamental
circuit partners. We can let the matroid choose new partners after
one contraction. This gives a two-sided estimate.

## The reserve test

Reserve a set R. At each outsider z outside R and W let

    S_z(R) = {y ∈ W : every x P y outside R has w(x) < w(z)}.

Require that R ∪ S_z(R) spans z, simultaneously for all such z.
Let ρ be the minimum rank of a successful reserve. Then

    ρ ≤ m ≤ ρ + D.                                             (1)

More precisely, for each successful R,

    |G − W| + |G ∩ W ∩ R| ≤ r(R) + D.                         (2)

Reserving the closure of R can only help, at the same rank. The
reserve may be chosen knowing the full input in an analysis. A
comparison algorithm using W for prediction need never find R.
The two bounds can differ by exactly D. Take a starting order and
a batch attaining D and predict its endpoint basis. The empty
reserve succeeds by the interpretation below.

**Lower bound on misses.** Reserve G − W. Every outsider still
being tested lost in the true scan. Its earlier winners either
belong to R or are earlier members of W, hence in S_z(R).
Those winners span it. This proves ρ ≤ m.

**Upper bound on misses.** Give w positive integer positions.
For each x set g(x) equal to the largest w position of a weak
P-predecessor outside R, default zero, including x itself if outside
R. Sort by (g,w) to get u. This respects P by transitivity. Only
reserved labels can move forward relative to unreserved ones.
Consequently no unreserved loser at w can win at u.

Advance all members of W to immediately after their last strict
P-predecessor in u, or to the front, ordering ties by u. Call the
result v. Every mixture of old and new slots is legal. For each
tested z, all members y of S_z(R) now precede z. Indeed each strict
predecessor x of y has g(x) < w(z) = g(z), since all its weak
predecessors are strict predecessors of y.

Scan v after contracting R. The picks I all belong to W − R by
the reserve test. There are r(E) − r(R) of them. Every pick wins
even without the contraction by diminishing returns. Every member
of I − G was a loser at u, hence is a gain in this **one batch on
the original matroid**. So

    |G ∩ (W − R)| ≥ |G ∩ I| ≥ r(E) − r(R) − D.

Rearranging gives (2). In particular we never pay separately for a
reserved label that was wrong in the prediction. As in the
[batch graph proof](BATCH_GRAPH.md), each gain switches independently.

## Exact interpretation and repair of a reserve

In M/R keep the original comparisons between survivors, including
transitive consequences via removed labels. Start at restricted w.
The reserve succeeds exactly when some independent batch can end
with all winners in W. The order v above restricted to survivors
realises the earliest available slots for W relative to unreserved
outsiders. Conversely, in any successful batch the winners before
z must have had **all** surviving predecessors before z in the
starting order. They are in S_z(R) and span z in M/R.

For an arbitrary starting R, the outsiders F picked by the
contracted v scan are precisely the z outside W ∪ R not spanned by

    R ∪ S_z(R) ∪ {x : w(x) < w(z)}.

Indeed the earlier surviving outsiders stay in order, and a
surviving W label precedes z exactly when it belongs to S_z(R).
For the reverse implication, an unreserved predecessor at or
after z remains there in u and prevents that move.

Then R ∪ F succeeds, with rank exactly r(R)+|F|. Each member of F
raises the contracted rank when picked. For success, induct through
the outsiders in true order. Earlier outsiders are reserved or
already spanned, and S_z only grows as z moves later or R expands.
In particular with R empty, F consists of true winners missed by W,
since the span test already includes every true predecessor.
Thus even this canonical repair has size between m−D and m.

## Consequences for failed triples

Now suppose W is a basis. Any physical set R hitting all triples
of the [earlier test](BATCH_COVER.md) succeeds. For every unreserved
outsider, each fundamental partner is either reserved or in S_z(R).
Therefore the old D+2h estimate improves to

    |W − G| ≤ D + min {r(R) : R hits the triples} ≤ D + h,

where h is the minimum number of labels hitting the triples.
This applies also to the union of role sets A,B,K. For example
the [binary equation algorithm](PARITY_COVER.md) may minimise
r(A ∪ B ∪ K) directly. For fixed B the [submodular algorithm](SUBMODULAR_PIVOT.md)
can use r(B) + r_{M/B}(A) + r_{M/B}(K), within a factor two of
the union rank before its additive error.

**A linear gap even for a feasible binary prediction.** Let W be
the m coordinate vectors yᵢ over the binary field, m ≥ 3. Add
s = Σ yᵢ and zᵢ = s + yᵢ. Order the yᵢ by increasing index in P
and impose yᵢ P zᵢ. Leave s unconstrained. W is feasible by putting
all its members first. Take true order

    y₁,z₁,y₂,z₂,…,yₘ,zₘ,s.

Reserving just s works since yᵢ is available before zᵢ. The empty
reserve fails at z₁. Every extension picks at most one outsider,
because every zᵢ has an earlier yᵢ and after one outsider wins
the prefix spans s. In fact every basis obtained this way contains
the first m−1 coordinate vectors. Before yᵢ, i < m, earlier labels
lie in the span of s and the previous coordinates, which excludes
yᵢ. Hence D ≤ 1, and advancing z₁ alone from the all-coordinates-first
order to just after y₁ gives D = 1.

For i = 1,4,7,… with i+2 ≤ m the triples

    (yᵢ₊₁, yᵢ₊₂, zᵢ)

are bad, since yᵢ₊₂ occurs in the fundamental support of zᵢ.
Any choice of one hit per triple is independent. Modulo s these
are distinct coordinate directions in a proper subset of the
coordinates. Thus every triple cover costs rank at least ⌊m/3⌋
while ρ = |G − W| = 1. There is little to predict despite the cost
of certifying via the original exchanges.

## Testing a proposed R

For a basis W define k = r(R) − |W ∩ R|. Testing a specified R
costs expected

    O(n + k L (1 + log₂ L)),     L = ⌈H log₂(2H)⌉, H = 1 + log* n.

Compute a clock on each y in W − R equal to the latest strict
P-predecessor outside R, default a bottom sentinel. One batch
of [set maxima](../../THEORY.md#verification-and-sampling) suffices.
In (M/R)|(W − R) take the minimum basis T at these clocks. The
corank is exactly k since W spans. Solve the reversed dual by
[rank-sensitive repair](../repair/ROOT_REPAIR.md) with zero
forecast and public tie breaks on repeated clocks.

Every strict clock prefix of T spans the corresponding prefix of
W − R in M/R. So z passes precisely when all its fundamental
partners in T have clock strictly below w(z). Use one more batch
of set maxima and at most one comparison per outsider. A loop
passes automatically. This is linear for k = O(n/(L(1+log₂ L))).
It gives no search algorithm for the best reserve.

For a rank-sized W the [repair threshold](../repair/THINNED_SQUARE.md)
makes E[D+ρ] ≤ cn with fixed c < 5/64 sufficient on each required
minor if W and P are prepared in expected linear comparisons.
The open part is the preparation. In particular the proof using
R = G − W only establishes the converse estimate in (1).

[Lean](../../LinearMatroid/RankBatch.lean) checks the rank accounting
and existence of the batch given support, the implication from
triple hits given fundamental supports, and sufficiency of the
actual missed winners. The count uses a full sorted enumeration
of the final order. The characterisation, example and comparison
algorithm above are written proofs. [Small binary checks](../../scripts/check_rank_batch.py)
enumerate reserves, including for dependent predictions.
