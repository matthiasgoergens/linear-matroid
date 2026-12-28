# Repairing collisions in Borůvka nominations

[Majority in a contraction](MAJORITY_CORE.md) gives a sufficient
condition for expected linear comparisons. In the smaller orientation
find a list covering the projected winners with more winners than
surplus candidates by a linear margin.

**[Nominate or describe a smaller forest](../general/DENSE_SEAL.md).** For
H = 1 + log* n the general expected comparison bound improves to
O(n H² log₂(2 + log₂ H) / log₂(2H)). The written proof uses
nominations when many vertices have low internal degree and a
compressed description of connected dominating sets otherwise.
Lean verification is partial.

[Adaptive basis nominations](../adaptive-tests/PAIR_ORACLE.md) can require Θ(n)
oracle calls even when each returns all row minima, on tight orders
in both polarities. Ordinary comparisons solve the example in linear
time.

[Suspending flats](FLAT_NOMINATION.md) weakens the condition below
to bounded rank of the cheaper alternatives.

Here is a sufficient condition for **expected linear comparisons on
arbitrary matroids**. It asks for a little information about many
fundamental cocircuits. The algorithm need never identify which
cocircuits meet the condition.

Minimise in a fixed strict order. Given a basis B define the row of b ∈ B by

    D(b) = {b} ∪ {x outside B : B − b + x is a basis}.

**Theorem.** Suppose that for absolute constants d ≥ 0 and δ > 0 we
can choose a basis B in expected O(n) comparisons such that, in expectation,
at least δn of its members are among the cheapest d+1 labels of their
own rows. We may choose either polarity, reversing the order in the dual.
The guarantee is required on every input. Then we can find the exact
optimum with Las Vegas expected O(n) comparisons.

The converse follows by choosing the optimal basis on the higher-rank
side. Thus this is another formulation of the main question. It differs
from [approximate prediction](../repair/PREDICT.md). Most labels of B may be
wrong, and even the rows counted towards δn can all have cheaper
alternatives. It also differs from [bounded possible-exchange degree](../exchanges/SWAP_COMPONENTS.md).
We count only actual improving exchanges at one chosen basis, regardless
of how many other exchanges are still consistent with the transcript.

For example, an expected O(n) total number of improving exchanges
suffices when the chosen rank is at least n/2. If the expected total is
at most Cn, at most Cn/(d+1) rows in expectation can have more than d
improvements. Take d ≥ 4C. An arbitrary basis need not work. In the
uniform matroid with the expensive half as B every row has n/2
improvements. The open step is to find suitable bases cheaply.

## 1. Suspend repeated nominees

Initially H is empty. With H suspended, every b nominates the minimum
of D(b) − H. Compute the **distinct** nominees W by one set minima
call. Record H and W, then add W − B to H for the next round.
Never suspend basis labels. Run rounds 0 through d. Every round costs
expected O(n) comparisons by [set maxima](../../THEORY.md#verification-and-sampling).

Write h and w for the respective sizes before each update. Use the round
maximising

    score = w − 3h.

If g rows satisfy the theorem's price condition then in round d all
g nominate themselves. Indeed, until it nominates itself each such
row spends a fresh cheaper outsider at every round. Hence w_d ≥ g.
If the maximum score is z, then

    h₀ = 0,    hᵢ₊₁ ≤ hᵢ + wᵢ ≤ 4hᵢ + z,    wᵢ ≤ 3hᵢ + z.

Induction gives wᵢ ≤ 4ⁱ z. Thus z ≥ g/4ᵈ. This calculation applies
even when the algorithm has no way to recognise the g rows directly.
In fact **any** method finding B and suspended outsiders H with
expected score Ω(n) suffices.

## 2. Keep one row per distinct nominee

For each x in W choose one row nominating x. Let I be these w row
indices, and contract C = B − I provisionally. The projection N = M/C
has rank w and contains W, since a nominated member of B must have
nominated itself.

**Claim.** W is exactly the optimum of N with H deleted.

Indeed for each retained row b, the hyperplane spanned by B − b
contains C and all labels cheaper than its nominee except possibly
members of H. The nominee is outside the hyperplane, so it raises
rank even after contracting C and processing all cheaper unsuspended
labels. This proves all w nominations and fills the projected rank.

Restore H. The new optimum in N lies in W ∪ H, since adding competitors
preserves every earlier rejection. Consequently solving just the core
N restricted to W ∪ H gives the projected answer. Every projected winner
is a global winner by diminishing returns. The contracted labels C are
still undecided. In particular, no guessed member of B has been forced
into the global answer.

## 3. Pay only for a half-sample

The core has size w+h and rank w. In its reversed dual of rank h,
recursively solve a fair independent half-sample. Apply the usual
[Karger filter](../sampling/SAMPLE_CUT.md) to the entire dual core. Every rejection
is a certified global winner in the original polarity of this step.
Contract just these winners in the original instance and recursively
solve the remaining minor. If working in reversed polarity, complement
the final answer when returning.

Conditional on the chosen core, the first recursive input has mean
size (w+h)/2. The filter leaves at most 2h labels in expectation, so
the second input has mean size at most n − (w+h) + 2h. Combined,

    expected recursive size ≤ n − (w − 3h)/2.

There is no recursive call to solve the whole core. Averaging over the
basis choice gives a shrinkage factor at most 1 − δ/(2·4ᵈ). With fresh
coins this gives a geometric bound on expected total size as in the
[three-child argument](../repair/PREDICT.md#the-three-sizes). All filtering and
nominations are exact. A failed choice costs comparisons but cannot
produce an incorrect answer.

## Two contrasting examples

* Take B to be the unit vectors in a binary representation and add one
  outsider equal to their sum, cheaper than all of B. All rows nominate
  the same outsider. Round one suspends it and recovers all rows, for
  score r−3. One may add arbitrarily many expensive outsiders without
  changing this example.
* In the [hidden binary blocks](../lower-bounds/BATCH_BARRIER.md#even-prediction-needs-adaptive-comparisons),
  use the a columns as B. A row at S can improve only via b_T for
  T containing S. All such labels in later blocks are dearer, so each
  row has at most one improvement. Even the first round suffices here
  by the [opposite load bound](LOCAL_REPAIR.md). The set minima
  procedure can use many adaptive comparison rounds.

## Formal scope

[Nomination.lean](../../LinearMatroid/Nomination.lean) proves restoration and
lifting from the hyperplane witnesses and rank count, exhaustion of a
bounded list, the score recurrence and the net saving. The choice of
representatives from a basis, set minima implementation and probabilistic
composition are written arguments. No RAM bound is claimed.

[Mixed rows](ROWS.md) gives a more flexible target for represented
matroids and a Vámos obstruction to extending that projection directly.
[scripts/check_nomination.py](../../scripts/check_nomination.py) checks all dual samples in
7,680 ordered binary examples with a three-row identity basis and two
outsiders, plus larger random instances and mixed binary projections.
