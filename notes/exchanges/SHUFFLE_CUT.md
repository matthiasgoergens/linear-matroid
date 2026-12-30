# One shuffle splits every other shuffle

[Predicting a chain of greedy answers](FLAG_RADIUS.md) has an exact minimax error computed from ranks. Independent shortest paths fit auxiliary shuffles to desired scores.

[Guessing levels](SCORE_LAYERS.md) allows even infeasible guesses and costs at most two membership errors per unit of total displacement.

Colour the labels of an arbitrary matroid red or blue. Fix a strict
order inside each colour. A shuffle interleaves these two lists.
Write B for the red labels. They need not be a basis.

**Theorem.** Suppose we know the minimum basis H for one shuffle.
Partition the ground set into S = B △ H and its complement. For
**every** target shuffle, the minimum basis G is obtained by solving
two ordinary matroid problems independently, one on each cell A,

    (M / (H − A)) restricted to A.

Take the union of the two answers. Each answer is exactly G ∩ A.
The algorithm only needs B and H to construct the minors. It need not
know the internal orders or even the shuffle that produced H.

In heap language, a previously answered merge query on two ordered
sequences can split a new merge query into two disjoint problems.
The labels keep their internal orders. No list of partners is needed.

## Why the cut is exact

For any improving exchange at H, the outsider and insider must have
different colours. Otherwise the exchange would also improve the
auxiliary answer. Changing both colour and membership preserves
membership in S. Thus no improving edge crosses the cut. Apply
[improving cuts](IMPROVING_CUTS.md). Notice that both children use
H for the fixed labels, even if the target shuffle reverses many
cross-colour comparisons.

More generally, given auxiliary answers H₁,…,Hₖ, group labels by
their bit vectors of membership in B △ Hᵢ. Each nonempty group
supports an independent minor. Split successively using the answers
restricted to the current cell, which are still correct there by the
theorem applied to each auxiliary shuffle. The minors are obtained
by composing these contractions and deletions. No extra weight
comparisons are required. The auxiliary answers themselves cost extra.

## Processing a rectangle without sorting its matching

Now take B to be a basis. Let U be a cheap prefix of outsiders and
V an expensive prefix of B. Consider the shuffle with four successive
parts, each in increasing order,

    B − V,    U,    V,    (E − B) − U.

In the [rectangular rank matching](RANK_PROFILE.md), precisely the
dots of U × V improve for this auxiliary shuffle. Hence S consists
of their endpoints. We can obtain S using only two ordinary optimum
sets. The outsider endpoints are the minimum basis on U after
contracting B − V. The row endpoints are the maximum basis on V
in the dual after contracting the outsiders outside U. This follows
by running the auxiliary greedy scan first forwards, then backwards
in the dual. Both ranks equal r((B − V) ∪ U) − |B − V|.

Apply the theorem to solve inside and outside the endpoint set.
Even when the rectangle contains both signs, the two children
recover the original matching restricted to their respective labels.
Indeed every target shuffle restricts to the same optimum bits in
the child as in the parent. Compare two shuffles that differ by
swapping one adjacent outsider and row. They change the answer
exactly when this is a matched pair, by the matching formula.
Any pair can be made adjacent with its internal colour orders fixed.
The reference red labels in either child form a basis there by using
the all-red-first shuffle. This proves the matching assertion.

If all of U precedes all of V in the target, the entire S answer is
already known. All its outsiders win and all its rows lose. This can
handle a long chain in one batch. On a balanced uniform matroid take
U to be the outsiders in the cheapest half and V the rows in the
dearest half. They have equal size, both endpoint problems take
everything and this already fixes all changes. Recovering the dots
individually could require sorting.

## An approximate auxiliary basis

Let J be any predicted auxiliary **basis**. Make the same cut with J
and solve the target order on its two minors. The union F has rank-many
labels but may be dependent. Put D = H △ J. Then

    |F △ G| ≤ |D| + |D − (H △ G)| ≤ 2 |D|.

Equivalently, missing k auxiliary winners costs at most 2k missed
target winners. One can pass F to [prediction repair](../repair/PREDICT.md).
The first inequality discounts mistakes on labels where the prediction
actually agrees with the target.

**Proof.** Exactly D moves between cells. Consider an old cell A,
its new version A', and the expanded cell A ∪ A'. First fix the labels
outside the expansion to H and solve within it. Inside this minor
the reference basis is the restriction of H and exchanges are the
old exchanges on surviving labels. The old cut still has no crossing
improvement. Thus the answer on A is exactly G ∩ A. In particular
the incoming labels can be left free without interfering with A.

Now force the outgoing labels A − A' to J. The constraints are
feasible since J itself satisfies them and agrees with H outside
the expansion. This gives the new child. By the
[forced-change inequality](IMPROVING_CUTS.md#why-one-covered-label-costs-at-most-one-mistake)
each outgoing bit disagreeing with the expanded optimum pays for at
most one other bit change. On the outgoing labels this disagreement
is exactly agreement between H and G. Sum over the two old cells to
bound errors on the stationary labels, then allow one error per moved
label. The two child ranks add to the original rank because J is a
basis.

## Scope

This does not give an unconditional linear algorithm. Solving the
auxiliary rectangles can itself be expensive, and merely splitting
the labels does not reduce their total count. The usefulness of the
cut depends on how cheaply one can acquire endpoint sets and how
much easier the children become.

[ShuffleCut.lean](../../LinearMatroid/ShuffleCut.lean) proves the colour
argument, winner lifting under fundamental support hypotheses and the
final error accounting given the stationary bounds. The refinement,
matching and expanded-minor arguments are written proofs.
[scripts/check_shuffle_cut.py](../../scripts/check_shuffle_cut.py) checks the matching and
answer decompositions on 76,800 binary and 21,000 Vámos shuffle pairs,
also testing predicted cuts on the latter.
