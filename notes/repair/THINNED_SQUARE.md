# Keep the surprises and thin the rest

[Fresh tickets](FRESH_TICKETS.md) allow arbitrary pilot laws and optimise
the follow-up pool after the first solve.

[Filtering after thinning](../sampling/MIXED_FIBRES.md#filter-after-thinning)
saves additional labels without changing either completed side answer.

[A pilot sample](PILOT_SQUARE.md) raises the sufficient threshold to
313/2000 by using the predictor again inside the repair.

**Theorem.** On every strict weight order of every matroid, suppose
expected O(n) comparisons suffice to predict an arbitrary subset B with

    E |B △ G| ≤ δ n,      δ < 5/32,

where G is the minimum basis and δ is fixed. Then exact optimisation
takes expected O(n) comparisons on every input. With rank-sized guesses
the condition counts each miss twice. Nothing needs to be certified.

This improves the [single square](SQUARE_REPAIR.md) threshold of
3 − 2√2. Two changes matter. Keep the same prediction on the remaining
problem, so that every mistake discovered there is charged only once.
And after solving the first sample, keep all its surprises but pass
only a third of its predictable labels to the next solves.

## One round with three exact requests

Write X = E − B and use the [four corners](SQUARE_REPAIR.md#four-corners)
notation F(A,C) for greedy on A ∪ C after contracting B − A. Rows
are labels in B. Sample rows S and outsiders T independently at rate
1/3 per label. Request F₀ = F(S,T). Put W = T ∩ F₀ and U = S − F₀.

* Keep W and independently retain each other member of T with
  probability 1/3, obtaining T′. Request F₁ = F(B,T′).
* Keep U and independently retain each other member of S with
  probability 1/3, obtaining S′. Request F₂ = F(S′,X).

A request pays only for its unresolved ground. For F₁ apply the
original row filter from F₀ towards F(B,T) **before thinning**.
In the reversed dual on B ∪ T, test every row against the cheaper
dual prefix of (S ∪ T) − F₀. A spanned row wins in F(B,T) and
still wins after deleting T − T′. Contract these winners and W,
which wins by releasing rows and deleting competitors. For F₂ use
the original outsider filter from F₀ towards F(S,X). Outsiders
spanned by cheaper winners still lose after contracting S − S′.
Delete them and U. These two instructions are dual since dualising
the corner exchanges free rows and outsiders and swaps deletion with
contraction. No independence of B is needed.

Write aᵢ for winning outsiders and bᵢ for losing free rows, counting
labels in the completed corner answers. Set i = a₀+b₀. The initial
request costs n/3 in expectation. The first filters leave 3 E i
rows and outsiders in total by the ordinary sampling identity.
Indeed the test uses only strictly cheaper sampled predecessors,
whose rank closure equals that of the corresponding greedy prefix.
It ignores the tested label's own coin, and a sampled survivor is
exactly a sampled winner in the relevant orientation. The other
labels paid for are the extra retained labels beyond W and U.
Thus total requested size P satisfies

    E P ≤ n/3 + 3 E i + (n/3 − E i)/3 = (4n + 24 E i)/9.

## Filtering with a biased sample

Filter X against F₁ in M and B against the complement of F₂ in
the reversed dual of M (complement within S′ ∪ X). A failed test
certifies the predicted bit by prefix span, for any sampling law.
Let V count all survivors. Then

    E V = 9 E z − 6 E i,      z = a₁+b₂.

To prove the outsider half, expose S and every coin except the two
for x in X. Ask hypothetically whether x wins F₀ if sampled.

* If yes, x passes the final filter in every branch. Releasing rows
  and testing against any subset of the original competing outsiders
  only removes predecessors. It contributes 1/3 in expectation to
  each of a₀ and a₁, giving 9/3 − 6/3 = 1 survivor.
* If no, adding x to the sample changes no greedy decisions on other
  labels. Thus T′ off x is fixed. The final test ignores x's own
  inclusion. It contributes nothing to a₀ and contributes its test
  bit times 1/9 to expected a₁, since both coins must succeed.

Sum and apply the same argument to the reversed dual. No independence
of final survivors is claimed.

There are h = b₁+a₂ certified **mistakes**. Losing rows in F₁ lose
globally on restoring outsiders, and winning outsiders in F₂ win
globally on releasing rows. They all passed the final filters since
those filters only discard correct bits. Also z ≤ h, since

    a₁ − b₁ = r(B ∪ T′) − |B| ≤ r(M) − |B|
            ≤ r(M) − r(B − S′) − |S′| = a₂ − b₂.

Contract known winners and delete known losers. The residual has
size m = V − h and inherits exactly k − h mistakes if k = |B △ G|.
The greedy decisions on its remaining labels are unchanged.

## Why it terminates

Combining the two expectations cancels i exactly.

    9 E P + 4 E m ≤ 4n + 32 E h,       E m ≤ 8 E h.

Repeat on the residual with the inherited prediction and fresh coins.
Sum conditionally over any finite number of rounds, counting empty
rounds as zero. The total h is at most k on every path. Hence

    expected total requested size ≤ (4n + 32k)/9,
    expected total size scanned ≤ n + 8k.

In particular the loop terminates almost surely. Each scan uses
[set extrema](../../THEORY.md#verification-and-sampling) in expected linear
comparisons, with unweighted operations free.

Now use a fresh predictor at the start of each requested solve. Imagine
generating its children with mathematical exact answers before spending
comparisons on those children. Conditional on any input the expected
child volume is at most (4+32δ)n/9, strictly below n by a fixed factor.
Summing generations proves finite expected total size, hence almost
sure finiteness after skipping empty calls. On each finite tree the
fixings prove exactness by induction. This also handles a request
occasionally as large as its parent.

## Noisy auxiliary matroids

In [the noisy majority reduction](../sampling/NOISY_CORE.md) one can now replace
the penalty 12 by **32/5**. For integer d ≥ 1 require only on instances
oriented to rank r ≤ n/2 with n < 512 d r that

    E[w − h − (32/5)e] ≥ r/d.

Here the auxiliary problem has rank w ≤ r, corank h and e optimum
labels outside the true optimum. Use the same recursive prediction,
including truncation after contracting guesses. The potential
n + 64d min(rank,corank) drops at an internal call in expectation by
at least

    64d E[w−h] − E h ≥ 31r + (64d · 32/5 + 32) E e,

using E h ≤ r and E e ≤ r. A terminal call releases at least 512d r,
enough for the same error coefficient times its at most r misses.
The finite-depth argument there gives expected linear prediction work
and at most (1+32d)n/(64d · 32/5 + 32) expected misses. Twice this
fraction is strictly below 5/32. The theorem applies.

## Proof scope

[ThinnedSquare.lean](../../LinearMatroid/ThinnedSquare.lean) checks deletion
of greedy losers, survival after release, the conditional coin table,
the rank arithmetic, the round bound and its finite telescoping and
margin. The construction of the dual filters, probability conditioning,
recursion and auxiliary application are written proofs.

Lean also checks the auxiliary potential drift and strict error margin.
[The reference check](../../scripts/check_thinned_square.py) enumerates 48,357
weighted outcomes across uniform, loop/parallel and Vámos examples,
including dependent predictions. It checks every fixing and the exact
directional expectations by rank scans, without measuring comparisons.
