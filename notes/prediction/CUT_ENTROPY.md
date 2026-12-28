# A linear number of exchanges is allowed if cut answers are predictable

The [menu test](CONTEXT_MENU.md) can optimise the mean cut cost K
to additive εn without requiring any plan to have sublinear K.
What matters is the description length of a good plan and the answer
to **one random cut**, given the plan and the cut. These answers
are auxiliary optima. The entropy of the original optimum can still
be linear.

## An oracle inequality

Use the setup and notation of the menu test. More generally, give each
plan i and cut c any known nonnegative integer loss Lᵢ꜀ on the bases
of its minor, with minimum zero. Require that exchanging one basis
element changes the loss by at most one. Thus L is 1-Lipschitz for
exchange distance, by successive basis exchange. In the application
L is distance from the reference rows.

Fix the order. Let Kᵢ be the uniform cut average of Lᵢ꜀ evaluated at
the actual cut optimum Fᵢ꜀. For plan weights π and local guess
distributions u define, in nats,

    hᵢ = ln(1/πᵢ) + E_c ln(1/uᵢ꜀(Fᵢ꜀)).

Take b = 1/(1−p/2), λ = ln b and let H = minᵢ (hᵢ + λ Kᵢ).
For p,τ in (0,1] and T ≥ 1 we can select a plan I with

    E comparisons ≤ p n ⌈log₂ n⌉ + T + H/τ,
    λ E K_I ≤ (1+n/T) H + nτ + ln 4.                           (1)

In particular for any fixed ε > 0 and C, in expected linear
comparisons we can achieve

    E K_I ≤ min { Kᵢ : hᵢ ≤ C n/⌈log₂ n⌉ } + εn

when the set is nonempty and n ≥ 2. To see this, write ℓ = ⌈log₂ n⌉,
choose T a sufficiently large constant multiple of n, τ = 1/ℓ
and p = D/ℓ for a sufficiently large constant D. Here
p/2 ≤ λ ≤ p and every Kᵢ ≤ n. The term nKᵢ/T and the terms divided
by λ can each be made at most εn/2. Sort for the bounded sizes ℓ < D.

## How to apply the penalty

Before running the [menu algorithm](CONTEXT_MENU.md#the-test),
multiply each local guess probability u(D) by b^(−L(D)). Put the
remaining mass on a fixed zero-loss guess. Call the result w. Then

    ln(1/w(F)) ≤ ln(1/u(F)) + λ L(F),
    E_{D drawn from w} b^L(D) ≤ 2.

The first inequality gives the comparison budget and bounds the
relative entropy of each saved distribution against its initial
distribution by H + ln 2. For the second bound in (1), let v be
the number of violated thresholds at D. The [sampling lemma](THRESHOLD_LIST.md#avoiding-selection-bias)
at generating-function argument 1/2 gives

    E_A [ b^L(F) 2^(−v) ] ≤ b^L(F) (1−p/2)^d(D,F) ≤ b^L(D).

Averaging over the initial distribution thus gives at most two.
Use the menu's selection-bias inequality with score λ L(F) − v ln 2,
then use E v ≤ nτ + nH/T and ln 2 ≤ 1. This proves (1). All weights
stay rational for rational inputs. [Lean](../../LinearMatroid/ContextMenu.lean)
checks the moment cancellation in `tilt` and the weight update.
The entropy and minimax steps are written arguments.

## A distributional target for arbitrary matroids

Fix a family of allowed plans whose local problems admit expected
linear comparisons in total on every input. Bounded-size blocks
are enough for this requirement. Suppose **for every prior on orders**
there is a possibly random choice J depending on the full order
such that, for an independent fair cut c of J,

    E K_J ≤ n/8192,
    entropy(J) + entropy(F_Jc | J,c) ≤ C n/ℓ.                   (2)

Then arbitrary matroids admit Las Vegas expected linear comparisons
if this holds uniformly over the matroids. We have no proof of (2)
in general. The choice J is an existence witness with access to
the order. The algorithm need not compute it.

Indeed take π to be the law of J and u the conditional laws of F_Jc.
One can round to positive rational probabilities at a cost of at most
ln 2 per distribution in expected description length, by retaining at
least half of each original probability. By averaging H ≤ h_J + λ K_J
we get the same additive εn comparison guarantee against E K_J
under the prior. For example take ε = 1/32768. The expected cost is
at most A n for an absolute A ≥ 1. Apply finite minimax with payoff

    K_I + comparisons / (32768 A).

After fixing coins, pruning repeated comparisons and filling unreachable
branches arbitrarily, there are only finitely many trees with plan
outputs. We get one mixture with expected payoff at most 6n/32768 on
every order. This leaves slack for rational approximation. Thus the
selected plan has expected K at most n/4096 with expected O(n)
comparisons on each order. Use [random cut repair](CROSS_CONTEXT.md)
with fresh coins. This also works after a common linear-cost
preparation if the hypotheses are imposed on each resulting conditional
problem and the menu at that transcript.

For a distinction between the parameters, take q parallel pairs.
Keep all but s pairs intact as blocks. Split each of the last s into
two singletons and take the dearer element as the reference row there.
On a prior with those s orientations fixed and all other orientations
independent and fair, the single plan has K = s/4. Each cut answer
is deterministic given the cut. Taking s a sufficiently small fixed
fraction of q gives linear K and linear original answer entropy, with
zero description cost in (2). This example isolates the parameters.
