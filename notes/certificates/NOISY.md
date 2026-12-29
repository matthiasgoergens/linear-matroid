# Noisy partial answers suffice

[Mixed blocks](../adaptive-tests/MIXED_FREEDOM.md) can defeat the binary forest count. On binary matroids, if many labels can reach high thresholds using bounded blocks, disjoint local minima already give many accurate predictions.

[One-sided short proofs after any transcript](../lower-bounds/MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

[The exact row mistake test](ROW_DEFECT.md) allows arbitrary sets
in place of cocircuits when few minima can be wrong together.

[Shared padding](../structure/SHARED_PADDING.md) transfers prediction accuracy with
arbitrarily small loss even when almost every half is a basis.

[A rank bound on late rejections](../sampling/RANK_TAIL.md) makes the paired
reduction robust. Additive rank error e leaves at most 2h+84e
undecided labels after six small-error repairs.

[Noisy majorities](../sampling/NOISY_CORE.md) allow mistakes in a recursive
auxiliary problem. For restrictions the best expected score is
a distance to a transformed basis polytope at balanced rank.

[Context-dependent suspensions](CONTEXT_SUSPEND.md) extend mixed
nominations to rows with many cheaper alternatives but few possible
simultaneous winners.

**Theorem.** The following task suffices for Las Vegas expected linear
comparison optimisation on all matroids. On a matroid supplied as two
disjoint bases of size q, predict a set W of winners using expected O(q)
comparisons. For an absolute δ > 0 require on every fixed strict order

    E[|W| − 96 |W − G|] ≥ δq,

where G is the true minimum basis. The direction is fixed. The predictor
can abstain on any labels, need not produce an independent set, and need
not certify a single answer. Its output may be wrong on every invocation.
Conversely an exact solver trivially suffices.

This joins [one-sided progress](../projections/PARTIAL_STEP.md) to [prediction and
repair](../repair/PREDICT.md). In particular it gives an alternative to the
[linear projection argument](ROWS.md) for arbitrary matroids.

## Accumulating guesses

First suppose that at each m-element minor we can predict an independent
set I of winners in either polarity, with expected score

    E[|I| − 95 |I − G|] ≥ cm

and expected cost O(m), for a fixed positive constant c. The one unit
of slack pays for trimming dependent predictions below. Complementing
the problem reverses the strict order, so in the other polarity we are
predicting losers.

Force the retained winners by contraction, or the retained losers by
deletion. Predict recursively on that minor with fresh randomness and
lift the resulting basis. No current guess is used as a certified answer.
This procedure builds only a full prediction.

**Mistakes add.** Let I be the independent predictions in the current
polarity. The true greedy basis of M/I is a subset of G − I. Indeed
raising rank over all of I and the cheaper remaining labels implies
raising rank over the cheaper labels alone. Therefore every false
positive of the lifted prediction lies in I − G or is a false positive
in the child. Changing polarity preserves the distance between two bases,
since false positives and false negatives have equal counts. This proves
the bound even when the polarity changes adaptively.

The expected sum of active sizes is at most n/c by geometric shrinkage.
The retained sets account for at most n labels in total, so summing the
conditional inequalities bounds expected mistakes by n/95. Empty steps
are harmless. These bounds follow first for finite truncations and then
by monotone convergence. The [three-child prediction argument](../repair/PREDICT.md#the-three-sizes)
still works at n/95 in place of n/96. Its expected size factor is at
most 37/48 + 19/95 = 233/240 < 1. It yields an exact solver using
fresh predictions throughout its own recursion. The guesses made in
one pass are never inherited as constraints by that exact solver.

## Two supplied bases suffice

Use the [density cut and padding](../projections/PARTIAL_STEP.md#choosing-a-direction-without-comparisons)
at each step. It supplies a problem on two bases of size q ≥ m/4,
q ≤ m, whose true winners are all real and lift to winners in one
polarity of the current minor. Drop predicted copies. Every dropped
copy was a mistake. A real correct prediction stays correct on lifting.
Independence in the padded problem implies independence in the chosen
polarity, since the real problem is a restriction of a contraction there.
Thus the score for independent predictions cannot decrease.

For dependent predictions, keep a maximal independent set I of the
real guesses in the chosen polarity. If e = |W − G| in the padded
problem, the real correct guesses form an independent set of size
|W|−e. Thus |I| ≥ |W|−e, and at most e retained guesses are wrong.
The retained score with coefficient 95 is at least |W|−96e. Hence
we may take c = δ/4.

## Mixed cocircuits in an arbitrary matroid

Suppose that on two supplied bases we can choose O(q) cocircuits using
expected O(q) comparisons. Suppose the union of their cheapest d+1
positions has expected size at least εq for absolute constants d and
ε > 0. Take all positions when the cocircuit is smaller.

**This suffices for exact optimisation of arbitrary matroids.** The
cocircuits can come from unrelated bases. Even complements of arbitrary
flats suffice.

Run d+1 rounds. In each round use [set minima](../../THEORY.md#verification-and-sampling)
to find the distinct minima W of the nonempty supports remaining after
deleting the previously nominated set H. Record the round and add W to H.
For a nominated x, every cheaper undeleted label lies in the witnessing
flat and x lies outside. Thus W is a subset of the optimum after deleting
H, and in particular independent. On restoring H at most |H| nominees
can be displaced. Indeed all original winners outside H survive deletion,
and the rank cannot rise under deletion.

Choose the round maximising z = |W| − 96|H|. It gives an independent
prediction with score at least z. With h the cumulative count, each
round has h' ≤ 97h + z, so after d+1 rounds

    96h ≤ (97^(d+1) − 1) z.

All the first d+1 positions are now covered, because each round in
which one is still missing spends a fresh cheaper label in its support.
Hence E z ≥ 96εq/(97^(d+1) − 1). No supplied projection, representation,
or knowledge of which nominees survive restoration is needed. The
[Vámos obstruction](ROWS.md#why-the-projection-needs-justification-for-abstract-matroids)
still rules out a particular simultaneous quotient.

The outstanding task is **choosing** supports with this guarantee.
An exact optimum would supply suitable fundamental cocircuits at once.
This implication alone supplies no algorithm to find them cheaply.

## Formal scope

[Noisy.lean](../../LinearMatroid/Noisy.lean) proves that a finite pass mixing
contractions and deletions returns a basis and bounds its false positives
by the sum of the local mistakes. Both steps use the primal rank function
directly, so the accumulated bound requires no formal duality assumption.
It also proves the restoration error bound, score recurrence, trimming
arithmetic and revised three-child budget. Padding, expected-cost
composition and the application to set minima are written arguments.

[Prefix reduction](../pivots/FLAT_PREFIX.md) shows it suffices to solve this
prediction problem under a strong order promise on two supplied bases.
