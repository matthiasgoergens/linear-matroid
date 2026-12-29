# Even a one-percent sample can encode the whole problem

[Sample scores](SAMPLE_SCORE.md) converted approximate two-copy
answers on large random samples into predictions for the original
matroid. We can choose the matroid **before** sampling to make this
work at any fixed positive density. The unknown order is arbitrary
throughout. All costs count only comparisons.

## Equivalent problem

Fix any constants 0 < p ≤ 1, 0 ≤ e < 0.348 and 0 < δ ≤ 1.
Take a matroid partitionable into two bases. Include each label
independently with probability p to get S. In the [two-copy
problem](HALF_VOTES.md) freeze one copy of each label outside S.
Let cⱼ be the exact greedy count in {0,1,2} at each sampled label.

**General Las Vegas expected linearity is equivalent to** being
able to guess these counts in expected linear comparisons with

    Pr[Σ_{j in S} |guessⱼ − cⱼ| ≤ e |S|] ≥ δ.

For example, 1% sampling, absolute error one third of sample size
and success on 1% of runs suffice. The algorithm need not recognise
success. The reduction also works with a uniform sample of size
floor(pN) on N labels. Constants in the linear bound can depend on
the three parameters.

The hard direction still holds if we offer the solver the following
advantages, for any fixed ε > 0.

* The labels come in public blocks of the same constant size d,
  interchangeable within a block. Each block is consecutive in the
  hidden order, with public internal order. Only the order of the
  blocks is unknown.
* It need only guess **one total count per block**. Charge the sum
  of absolute errors of these totals.
* We may require success probability δ only conditional on samples
  where the counts differ in total absolute distance by at most ε|S|
  from some array constant at 0 or 2 within each block. The solver
  does not get this array. The cost bound is unconditional.

Here d can be chosen sufficiently large as a function of the constants.
There is no implication from a solver for one prescribed small d.
In the easy direction solve the actual two-copy minor exactly on
2|S| occurrences, simulating comparisons within a label for free.

## An ordinary random restriction suffices too

There is a simpler version with **no freezing and no two-copy
operation**. Take d a large constant, k = floor(pd) ≥ 1. Start
from any M partitionable into two bases on n keys. Make a matroid
on dn labels in interchangeable blocks, with capacities **k r(A)**
on block unions. It has rank kn/2, hence density k/(2d) ≤ p/2.
The two original bases partition the expansion into 2d/k bases
if k divides d (group k copies of a basis at a time). For example
at p = 1/100 and d a multiple of 100 these are 200 disjoint bases.

Sample with probability p and ask for the ordinary minimum basis
of the restriction. **Predicting it to Hamming error below 0.174
times the sample size by any fixed margin, with any fixed positive
probability in expected linear comparisons, suffices for general
linearity.** Even predicting the counts per block to that total
absolute error suffices. Thus a random sample at exactly twice
the original rank density need not simplify the comparison problem.

Indeed let zᵢ be the selected count in block i and G the original
minimum basis. With k available copies in every block, greedy takes
all k in each winning block and none elsewhere, by the symmetric
copy rank formula. Extra copies beyond k cannot change these totals
since each block has rank k and copies are consecutive. Delete
copies down to the actual sample sizes, keeping the earliest ones.
Every retained winner still wins. Hence on **every** sample

    Σᵢ |zᵢ − k [i ∈ G]| ≤ 2 Σ_{i in G} (k−sᵢ)₊.

Indeed each winning block retains min(k,sᵢ) winners, and total
rank cannot increase. If sᵢ exceeds k, only its earliest k labels
can ever win by symmetry. The actual sample mask therefore differs
from the original answer repeated within each block in at most
Σ_{i in G}|sᵢ−k| bits. For decoding divide guessed totals by k,
clip to [0,1] and use these probabilities as guesses. The final
argument below applies with error bound (e|S|+2Δ)/(kn) instead
of (e|S|+2Δ)/(2kn), where here e < 0.174.

## Make the contraction match the sample

Start with an arbitrary two-basis matroid M on n keys. Write r for
its rank function and σ(A) = 2r(A) − |A|. Thus σ ≥ 0 with endpoint
values zero. Choose integers 1 ≤ k ≤ d with d−k even. Make d labels
in block i for each key i. On unions of blocks impose the capacities

    b(A) = (d−k)|A|/2 + k r(A).

That is, make a matroid N by the [symmetric copy construction](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
with rank min_A [b(A) + |Y outside the blocks in A|] on Y.
The proof works unchanged with d ≥ b({i}) copies. The two original
bases give a partition into two bases of N. Give each side (d−k)/2
labels per block, plus all k remaining labels when that side contains
the key. Both sides meet all capacities and attain b(E) = dn/2.

The modular term is important. Freezing one of each pair outside
the sample absorbs the baseline capacity. The original rank then
acts at scale **k**, which we can set close to pd.

Let sᵢ be the number sampled in block i. Let yᵢ be its sampled
count minus sᵢ, equivalently the total count including frozen
copies minus d. For the true optimum of M write gᵢ = +1 for
winners, −1 for losers. We have **on every sample**

    Σᵢ |yᵢ − k gᵢ| ≤ 2 Σᵢ (k−sᵢ)₊,                              (1)
    Σᵢ Σ_{j sampled in i} |cⱼ − (1+gᵢ)| ≤ Σᵢ |sᵢ−k|.            (2)

In particular when every block samples k labels, each sampled
label gets exactly twice its original key's membership bit.
Excess samples alone leave every centred total correct.

## Proof by varying the cost of a disagreement

The two-copy counts are feasible exactly when they sum to dn,
respect the individual bounds and satisfy the doubled capacities
2b(A). Indeed all other rank inequalities follow by charging at
most two per label outside A, and matroid union suffices.
Equivalently the integer vector y satisfies

    y(E) = 0,      −sᵢ ≤ yᵢ ≤ sᵢ,      y(A) ≤ k σ(A).

Every such vector can be distributed within blocks. The actual
greedy y is the vector of increments of

    F(X) = min_A [k σ(A) + Σ_{i in X △ A} sᵢ].

To see this, every feasible y has y(X) ≤ F(X) by the box bounds.
Conversely F is submodular by uncrossing minimisers (each absolute
bit difference is jointly submodular), has zero endpoint values,
and changes by at most sᵢ on toggling i. Its greedy increments
therefore satisfy all three constraints, since F ≤ kσ. They attain
every prefix bound. The occurrence greedy answer also maximises
every prefix count, and blocks are consecutive, so its totals agree.

Increase sᵢ to max(sᵢ,k). The new function is exactly kσ since
σ changes by one in absolute value per toggle. Its increments are
k gᵢ. Put hᵢ = (k−sᵢ)₊. The change of the joint table is

    h(X ∪ A) − h(X ∩ A).

Along any increasing chain of pairs (X,A), its positive variation
is at most Σ hᵢ since both terms increase. By [contraction of
variation](../adaptive-tests/PROJECTED_VARIATION.md#1-a-contraction-theorem)
the same bound holds after minimising out A. Apply it on the true
prefix chain. Both increment sums vanish, giving (1). The left
side of (2) is Σ (sᵢ − gᵢ yᵢ), at most Σ (sᵢ − k + 2hᵢ) by (1).
The coefficient one is sharp. If every sᵢ ≥ k equality holds.

## Decode with constant overhead

Choose k within two of pd with the required parity. For either
sampling scheme E|sᵢ−k| ≤ √(pd) + 3 by the binomial or
hypergeometric variance bound. Given arbitrarily small η > 0,
choose d large enough that

    Δ = Σ |sᵢ−k| ≤ η k n

except with probability at most δ/4 by Markov. Thus |S| lies
between (1−η)kn and (1+η)kn on this event. Taking η/(1−η) ≤ ε
ensures the purity promise by (2). Even under conditional success
the probability of both success and this event is at least
δ(1−δ/4) − δ/4 ≥ δ/2.

Subtract sᵢ from each proposed total, divide by k and clip to
[−1,1]. Use this as the mean of a random prediction sign. On
success and the good event, (1) bounds the mean error fraction by

    (e |S| + 2Δ)/(2kn) ≤ e/2 + (1+e/2)η.

Choose η so this is strictly below 0.174. Independent rounding
gives the same bound with arbitrarily small fixed extra slack
with high probability for large n, by variance at most n. Repeat
independently a constant number of times and select a candidate
by testing a constant number of uniform original keys against the
whole ground, as in [sample validation](SAMPLE_SCORE.md#turn-large-weights-into-ordinary-predictions).
The probability of no good candidate and the expected loss in
selection can both be made smaller than any fixed positive margin.
Sort bounded small inputs. Each comparison of expanded labels
uses at most one original comparison, and d is constant.

Finally [shared padding](../structure/SHARED_PADDING.md) transfers
this strictly sub-0.174 error fraction to arbitrary matroids with
arbitrarily small loss. [Ticket replay](../repair/TICKET_REPLAY.md)
gives exact expected linearity.

This explains a limitation of thinning. Sparsity of the sample
and near-unanimity within interchangeable groups can coexist with
the full general problem. Finding a suitable algorithm even under
these promises remains open.

[Lean](../../LinearMatroid/CloneSample.lean) verifies joint submodularity,
the variation bound after minimisation under the stated Lipschitz
and minimum hypotheses, and score arithmetic. The construction,
identification of the increments and probabilistic decoding are
written arguments. [Direct enumeration](../../scripts/check_clone_sample.py)
checks all 11 two-basis matroids on two and four keys, four choices
of (d,k) and all block sample sizes. Of 22,666 cases, 13,184 attain
equality in (2) with positive error.
