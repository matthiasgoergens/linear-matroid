# A common basis chosen in hindsight

[Hidden batches of winners](../lower-bounds/PREFIX_ROUNDS.md) obstruct this test even for a sufficiently large constant number of draws if comparison rounds are limited.

[Two draws suffice](HIDDEN_GRID.md) under a diameter condition on the long gaps of just one draw.

Suppose you could see ten plausible price lists at once. Could you find
one team that fills many cheap prefixes on each list? The
[sequential test](FACE_SURVIVAL.md) asks you to commit to the prefixes
of each list before seeing the next. We can remove that restriction
if the number of lists grows logarithmically. Even the team can vary
between lists under a shared information budget.

## A decision criterion

Minimise in strict order. Let ℓ = ceil(log₂(2n)). Consider every
matroid of rank at least n/5 on n labels and every prior on its orders.

1. Compare actual prices, spending at most Cn comparisons in expectation.
   Keep the transcript T including the coins.
2. Draw ℓ independent orders from the posterior given T. All subsequent
   computation on these hypothetical orders is free.
3. Seeing **all** draws, find one basis B. On at least half the draws,
   require at least n/10 distinct positive ranks with a prefix P of
   that draw satisfying |B ∩ P| = r(P).

**Theorem.** A universal C giving success probability at least 1/2
is equivalent to worst-input expected linear comparisons for exact
optimisation on arbitrary matroids. The positive implication from an
exact solver is immediate. All posterior orders have the same optimum
almost surely, and it fills every prefix.

If linearity fails, there is a sequence of priors where after any
expected O(n) comparisons the expected **maximum fraction** of draws
served tends to zero. This holds for any fixed positive fraction of
ranks and even with the following relaxed definition of service.

* For at least γn members x of B, at most d cheaper outsiders y can
  replace x in B, ignoring a set of at most Hn/ℓ outsiders shared by
  the rows of that draw. Here γ > 0, d and H are fixed. Neither the
  members nor the ignored set need to be identified.

Indeed, append the empty and full prefixes to the filled ones and
take consecutive differences. At least δn blocks increase rank if
there were δn distinct positive ranks. At least δn/2 of these have
size at most ceil(2/δ). Pick one basis member in each small block.
Every cheaper outsider before its block is already spanned by the
basis members of the preceding prefix, so cannot replace it. Only
competitors within the block remain.

## Why a short public list fails on hard priors

If linearity fails, take the [local record](LOCAL_RECORD.md) with
price a tending to zero. Dualise and reverse if necessary to get
rank at least n/2. Complementing predictions preserves errors.
For every experiment costing expected O(n) comparisons and guessing
q memberships with e errors, its inequality (1) gives

    E[q − 96e] ≤ O(an) = o(n).

For every fixed D, **any** list of at most exp(Dn/ℓ) bases computed
from T has probability o(1) of serving the actual order even once
under the relaxed definition. Here is the reduction, spelling out
why the two-basis input promise in earlier applications is unnecessary.

Suppose success has probability bounded below on a subsequence.
Sort m = ceil(n/ℓ) uniform labels drawn with replacement, using
O(n) comparisons. With probability bounded below some listed basis
has a mask covering at least γm/2 draws whose union of cheaper
competitors has size at most dm + Hn/ℓ. Indeed fix a witnessing
basis and its good rows before sampling and use the binomial tail.

Apply the [hidden target sample test](../certificates/HIDDEN_TARGETS.md#the-sample-test)
through its poor-plan bound. These steps use only the incidence
graphs, here one fundamental cocircuit per basis member. The capped
scan on plans and masks costs O(n). For some constants b > 0 and
integer u ≥ 1, the selected plan has in expectation at least bn
rows with fewer than u cheaper competitors outside some unknown set
of size at most ηn. Count zero on failure. We may choose any small
fixed η **after** b and u.

Apply [mask cover](../certificates/MASK_COVER.md#consequence-for-matroid-optimisation)
with allowance u−1. The suspension K has expected size at most n/j,
and at most 4u(j+1)ηn good rows are missed in expectation. Take u
rounds of simultaneous minima in the remaining cocircuits, suspending
each round's distinct nominees. These linear-comparison steps only
need at most n rows and flat complements. Each nonmissed good member
outside K must be nominated, since every failed round removes a
cheaper competitor. In a round of w nominees after h previous ones,
all w are optimal in the restriction by the flat test. Restoring
the h+|K| labels displaces at most that many winners by greedy.

Choose the round maximising z = w−96h and guess its nominees are in.
The final count is at most (97^u−1)z/96 by iteration, and at least
bn−4u(j+1)ηn−n/j in expectation. Thus E[z−96|K|] is Ω(n) by taking
j sufficiently large and then η sufficiently small. This contradicts
the record. No auxiliary optimisation calls are needed.

## From lists to hindsight

Condition on T. For L = ceil(exp(Dn/ℓ)), greedily add bases to a
public list while one covers more than 1/L of the original posterior
mass still uncovered. After at most L steps let A be the covered
orders. The list bound (increase D for rounding) gives E Pr(A|T) = o(1).
Every basis has probability at most 1/L of a fresh hit, meaning
service outside A.

For k independent draws, give each basis capital one and multiply
it by L per fresh hit. Its expected multiplier is at most two.
If **any** basis gets t fresh hits, total capital reaches L^t. Hence

    Pr[max fresh hits ≥ t | T] ≤ #bases · 2^k / L^t.

For k = ℓ and t = ceil(εk), take D > 2/ε. Since #bases ≤ 2^n the
bound vanishes. The expected fraction in A is o(1), so the expected
maximum fraction served is at most ε + o(1) for every fixed ε > 0.
The same proof works for k ≥ cℓ with D adjusted for c > 0.

## Different bases on different draws

Let X be the tuple of k draws. Permit a joint random choice Y of
k bases with conditional mutual information I(X;Y | T) ≤ C'k n/ℓ
in nats. For k = ℓ this is O(n). Repeating one hindsight basis
uses at most n ln 2 nats. The more general budget even allows public
randomness to generate enormous lists of possible answers.

Compare the joint law with the law making X and Y independent
given T while keeping their conditional marginals. Under the latter,
conditional on T,Y, the number F of fresh hits using the respective
bases satisfies E[L^F | T,Y] ≤ 2^k. Tilting that law by L^F and
using nonnegativity of relative entropy gives under the joint law

    E[F] ln L ≤ I(X;Y | T) + k ln 2.

Thus the expected fraction served is at most C'/D + o(1). Take D
arbitrarily large. In particular even a **single** draw cannot be
served with constant probability using O(n/ℓ) nats about that draw.
The witnesses for service are never charged.

## What remains

Proving the universal experiment would settle the upper bound.
Disproving it requires priors defeating **every** linear-budget
experiment, including adaptive comparisons. The hard priors above
are conditional on failure of linearity.

For fixed k the counting argument has a real limitation. Take a
uniform universe of floor(2^(n/k)) points and a plan for each k-set
serving its points. There are at most 2^n plans. Every k draws fit
one plan, yet exp(O(n/ℓ)) plans cover negligible mass. This is an
abstract relation. Whether actual matroid prefixes permit a constant
number of draws with full hindsight remains open here.

[Lean](../../LinearMatroid/OfflineSurvival.lean) checks the finite
capital bound for a rational averaging operator, arbitrary initial
hit counts and a supplied multiplier bound. The list reduction,
matroid arguments and information inequality are written proofs.
