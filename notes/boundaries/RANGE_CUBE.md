# Predicting from fractional cuts without forming intersections

[Sparse anchors](ANCHOR_ROUNDS.md) replace the comparison-height
factor by O(log³(2n)) with O(n) extra comparisons, using independent
moves to different gaps in the same batch.

[Random cut prices](CUT_PRICES.md) improve the K² promotion bound
to K√m for m cuts, or O(K^(3/2) √log(2+K)) for any number of cuts.

Let P be the comparisons learned so far, with cheap labels first.
Let R(A) be the [range of the number of winners](CHAIN_RANGE.md)
in A over all extensions of P. Give arbitrary subsets A nonnegative
weights c(A). Require the total weight of cuts separating x and y
to be at least one for every [possible exchange](../exchanges/SWAP_COMPONENTS.md).
These are the pairs whose adjacent swap can change greedy in a
compatible order. It suffices to separate all incomparable pairs.

    K = Σ_A c(A) R(A).

**Theorem.** Suppose P has height h. Choose levels increasing strictly
along the comparisons, using h levels. Take any fixed order within
each level. Greedy in level order gives a basis H satisfying

    |H − G| ≤ h K²

for **every** compatible true optimum G. Computing this prediction
takes zero further weight comparisons. Fractional covers, including
the minimum-cost one, can be found by unweighted search. No
intersection of the cuts is formed. Large families are allowed.

For example, a distribution of cuts with mean range r separating
each possible exchange with probability at least δ gives K ≤ r/δ.
The distribution can depend on the matroid and the transcript.

[Prediction repair](../repair/REPAIR_FRONTIER.md) now gives exact expected
comparison cost beyond preparation, for n ≥ 2, of

    O(n + h K² b (1 + log₂ b)),     b = 1 + log₂(1 + log₂ n).

So even for h growing, a sufficiently cheap cut distribution would
suffice. With the [recursive predictor](../repair/PREDICT.md) it is enough to
get expected h K² ≤ n/96 in expected linear comparisons on every
instance, including recursive ones. We do not know how to achieve
that for arbitrary matroids. The point is a new way to certify the
accuracy of a prediction without identifying specific correct bits.

## A stronger one-step statement

In any compatible order take an independent set W of d labels
which are all minimal in P and all **lose** in that order. Then

    d ≤ K².

This also works after contracting a fixed legal prefix. Every order
and adjacent exchange in the residual problem lifts by prepending
that prefix. Prefix winners stay fixed. Consequently each original
range upper bounds the residual range of the restricted cut and
the original cover still pays for every residual exchange.

To apply the statement, start conceptually with the true order.
Place the first level at the front in the chosen fixed order,
leaving the relative order of everything else alone. Every winner
new to the basis is from this level. Indeed the other labels can
only have gained predecessors. The new winners W are independent,
were all losers, and were minimal. Their number bounds the number
of substitutions exactly. Freeze the level as a prefix and continue.
Summing the one-step bounds proves the theorem by triangle inequality.
The algorithm itself only needs the final level order.

We can use different covers of cost Kᵢ in the successive minors and
pay Σ Kᵢ². At step i we need cover only edges incident to the
**chosen greedy winners of the level**, known in advance. Indeed W
is a subset of these, and each cube edge below moves a member of W.
We can also cap the charge at the number of chosen winners, or the
corank of the residual matroid.

## Independently promote the missing winners

For every subset S of W move just S to the front, preserving internal
orders. This is legal because its labels are minimal. Write G(S) for
greedy in the resulting order. Independence ensures each promoted
label wins. Everyone else can only have gained predecessors compared
to the initial order. Thus G(S) gains exactly S over G(∅).

Turning a single bit x on moves just x earlier. This adds x and
displaces exactly one winner y. In fact every other label can only
lose, and rank is fixed. The pair xy is a possible exchange. Slide
x left by adjacent swaps. The swaps stay legal, only the swapped
memberships can change, and x can switch from losing to winning
only once. The displaced label at that switch is y.

Importantly, the identity of y may depend on all the other bits.
No simultaneous matching or independence of displacements is assumed.

## One cut pays for many directions

Give the d promotion bits independent fair values. Fix a cut A, put
Y = |A ∩ G(S)|, and for x in W put sₓ = +1 inside A and −1 outside.
For fixed other bits the signed difference

    sₓ (Y with x on − Y with x off)

is exactly the indicator that the displaced pair crosses A. Write
D(A) for the sum over x of these crossing probabilities, and
Z = Σₓ sₓ (2·1[x in S] − 1). Conditioning on each bit gives

    D(A) = 2 E[YZ] = 2 Cov(Y,Z) ≤ R(A) √d.

Indeed Z has mean zero and variance d, and after centring Y at the
midpoint of its range the absolute deviation is at most R(A)/2.
This is related to the [count fluctuation argument](../channels/COUNT_NOISE.md).
Here **every cube vertex is a compatible greedy answer**, and only
the fair probability is needed.

The cover pays at least one in each direction for every setting of
the other bits. Thus d ≤ Σ c(A) D(A) ≤ K √d. This proves the square
bound, including the trivial empty case.

Equivalently the expected crossing frequencies of these cube edges,
divided by √d for d positive, give a fractional packing of mass √d
whose load on **every cut at once** is at most its range. This gives
a dual test for attempts to construct cheap covers.

## What fails without the height factor?

In the [doubled cycle](RANGE_UNION.md#a-cycle-with-doubled-edges)
the two cuts A,B and the singleton closing edge all have range one.
They separate every incomparable pair. In fact p and q labels have
different signatures, and all p labels are comparable to each other,
as are all q labels. Thus K ≤ 3. Yet with z last, the all-p-first
and all-q-first answers are disjoint bases of size 2m. Any one
prediction of that size misses at least m winners on one of them.
Here h = 2m. A bound independent of h on the distance to a single
basis is impossible even with constant K. Merging the two chains
is still cheap, so this example concerns the prediction guarantee.

## Verification

[RangeCube.lean](../../LinearMatroid/RangeCube.lean) proves legality,
membership of the promoted candidates and monotonicity for every
other label on a bit flip. It also proves the fair cube energy
inequality and the weighted square bound. For the latter, omit
zero-range rows, take the score to be twice the centred count
divided by the range and the row mass to be c(A)R(A). Then
`flow` is D(A)/R(A) and the `cover` premise is exactly the summed
coverage inequality above. The translation to these rows, adjacent
swap argument, passage through level minors and algorithmic
consequences are written proofs.

[scripts/check_range_cube.py](../../scripts/check_range_cube.py) checks the promotions,
possible edges and every cut inequality on 120 six-label binary
instances over all compatible starts and an eight-label example
with four independent promotions.
