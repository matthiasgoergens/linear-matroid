# Four public bases suffice for the partial prediction test

[Two disjoint bases](STRICT_GAME.md) now suffice for winner-only reports without the prefix promise.

[Charging for splits](CAP_RECORD.md) adds a connectivity profile at every scale, including within minor-closed classes.

Write A(N) for the worst optimal expected comparisons per label through
size N, with exact answers on every strict order. All structural work
is free. Here is a narrower version of the [report game](REPORT_GAME.md).

Fix any constant ε > 0. Consider only priors supplied with four bases
B₁,…,B₄ such that

* every label occurs in at least one and at most three bases,
* every set filled to rank by all answers in the support is filled
  by each Bⱼ,
* for the random true cheap-first order,

      E max_{prefix P} Σⱼ (r(P) − |Bⱼ ∩ P|) ≤ ε n.

**Decision criterion.** Expected linear comparisons on all matroids
are equivalent to the following assertion. For some fixed price u > 0
one can, on every such prior, compare adaptively and report any subset
of membership bits with

    E[number reported − 32768 mistakes − u comparisons] > 0.

One may use the entire prior. The subset can be empty on some runs.
Even one label with a sufficiently reliable cheap prediction would do.
The four bases can overlap and need not include the answer. Their
complements give the same coverage in the dual. The promise concerns
all prefixes at once, including ones unknown to the algorithm.

Exact linear optimisation gives the easy direction. For the converse
we construct a losing prior whenever A(N) is sufficiently large, at
price O(1/A(N)). This removes the weak prediction assumption in
[the five-base argument](PAID_BOX.md) for four references. It does
not give three.

## Guess one thing and contract another

Use a [local record](LOCAL_RECORD.md) maximising (V−ηW)/n at value d
through size N. V minimises expected Hamming errors plus a per
comparison, W sums bit variances. Let G be the answer and put
f(S) = r(S) − E|G ∩ S|.

Take S ⊆ T, X = T ∖ S, m = |X|, b = r(T) − r(S). Predict zero
throughout X. On the exterior use a single smaller prediction problem

    (M restricted to S) ⊕ (M contracted by T).

In particular we contract X even though we guessed that it loses.
This is legal because a prediction need not be a basis.

On S the restricted answer contains all original winners there.
On the complement of T the contracted answer contains only original
winners. Subtracting cardinalities, the expected exterior disagreement
is exactly f(S)+f(T). Write h = E|G ∩ X|. The exterior variance
is at most W + f(S)+f(T) by the Lipschitz bound for bit variance.
Use the defining upper bound on V for the exterior, or zero for an
empty exterior. Subtract the parent value dn+ηW to get

    d m ≤ h + (1+η)(f(S)+f(T))
        = (1+η)(b+2f(S)) − ηh.                              (1)

At S empty and η zero, every winner guessed wrong on X saves exactly
one error on the exterior. The entire bill is the rank of X.
For arbitrary S we pay twice its slack. The same proof works in
the reversed dual since complementing the bits preserves the game.

## A dichotomy at each size ceiling

Set l = 0.251. We want, for an absolute H, simultaneously

    b ≥ l m − H f(S)                                         (2)

and its reversed dual, on a record with 1/a comparable to A(N).
Take a sufficiently small **fixed** κ > 0 as specified below.
Ask whether every matroid through N has a predictor with expected
error at most 0.30 per label and expected comparisons at most
κ A(N) per label, both on every order.

**No.** Use the ordinary record above with η = 0.001, d = 0.29.
At price 1/(κ A(N)) the maximum must exceed d. Otherwise finite
minimax for the combined bill gives every matroid expected bill
at most 0.29025 per label on every order, satisfying both budgets.
At price zero the maximum is zero. Choose an intermediate price a
attaining d. Exact solution of the maximiser shows

    d/A(N) ≤ a ≤ 1/(κ A(N)).

Equation (1) gives (2) with H = 2, even with l increased to 0.28.

**Yes.** Use the [paid record](PAID_BOX.md#1-a-local-record-with-paid-calls)
with t = 1/256, d = 1/8192, η = dt/4. Its price satisfies
d/A(N) ≤ a ≤ K/A(N) for an absolute K independent of κ. In any
slice apply [the two policies](../sampling/TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
directly with advantage β = 0.20 on all restrictions, in the polarity
certifying slice losers. All training instances have size at most N.
The available gain β²/4 minus arbitrarily small fixed loss exceeds
1/128. Ordinary comparison rate is at most L = C(1+κ A(N)) for
an absolute C. Indeed replay repeats a bounded number of experiments
at the learner's budget, truncation multiplies that budget plus one
by a fixed factor, and filtering adds a fixed linear cost.

Choose κ so CKκ/d ≤ 1/1024. For sufficiently large A(N) we have
La/d ≤ 1/512. The [paid slice inequality](PAID_BOX.md#2-sample-in-any-slice)
now gives

    (1/2 + 1/128 − La/d)m ≤ 2(1+1/256)b + (2+η)f(S)/d.

This implies (2) with H = (2+η)/d. The order of choices matters.
We never assume a uniform linear-cost learner or pass to a limit
where its advantage might vanish.

## Finish the reduction

Both records obey the [local charge](PAID_BOX.md#1-a-local-record-with-paid-calls)
for ordinary experiments. With q expected reports, e expected errors,
c expected comparisons and posterior marginals p′ from initial p,

    d q ≤ ac + (2+η)e,          η E ‖p′−p‖₂² ≤ ac.

Thus q − 32768e ≤ ac/d in either case. Also (2) in both orientations
is exactly the [box condition](PAID_BOX.md#3-a-fractional-basis-in-a-box).
It gives a fractional basis x in [l,1−l] with
r(S) − x(S) ≤ 2H f(S) for all S. [Face rounding](../cuts/FACE_ROUNDING.md)
with four bases gives coverage and zero deficit on every common
tight set. The [quantile argument](PAID_BOX.md#4-from-every-cut-to-the-real-order)
gives the prefix promise for sufficiently large A(N). Explicitly,
a fixed K′-bucket selection grid uses O_{K′}(n) comparisons, so
E max_P f(P) ≤ O_{K′}(√a)n + ceil(n/K′). The size n tends to
infinity since d ≤ a A(n). Rounding bounds total deficit at each
P by 8H f(P) + 3√(8H n f(P)). Choose K′ large then A(N) large.
The references depend only on the prior and can be built into
every experiment. Since a/d tends to zero, this defeats any fixed
positive price if A(N) is unbounded.

**Scope.** [Lean](../../LinearMatroid/FourReferences.lean) checks both
exterior identities directly from greedy rank, the cancellation in
(1) and the numerical bounds for (2). The minimax, comparison
composition and polyhedral steps are written proofs drawing on
the linked notes. Finding a winning experiment remains open.
