# One bit of a random sum captures exact optimisation

[Estimating an ordinary sum](SCORE_WINDOW.md) also suffices, even with only constant success at error o(√N).

Give each label x an independent uniform k-bit integer aₓ. These are
public tags, independent of the unknown weight order. Sum the tags
on the winning basis G, keeping only k bits. Predict the **top bit**
of this sum. For example with k = 3 and winning tags 5, 6, 3 the
sum is 14, the residue is 6, and the requested bit is 1.

Choose any positive integer schedule k = k(N) tending to infinity,
however slowly. Use public tie breaks. Only weight comparisons count.
For arbitrary matroids, or any class closed under direct sums, the
following statements are equivalent.

1. Exact optimisation takes expected O(N) comparisons on every order.
2. One can guess the bit with success at least 1/2 + ε for some
   fixed ε > 0 using expected O(N) comparisons.
3. At depth CN one can guess the bit with advantage exp(−o(N))
   or better on all sufficiently large instances.

The predictions average over tags and private coins **on each fixed
order**. The predictor may use all tags before its first comparison.
The implication from 3 to 1 preserves C, giving worst-order expected
cost at most Cb on every b-label instance. The easy implications
follow by summation and Markov truncation.

With k = 1 this is [ordinary parity](CUT_PARITY.md) with independent
fair colours. With k = 2 the bit includes the parity of all pairs
of winners having odd tags, plus the XOR of the high bits. The
carry beyond a fixed number of colours is important to the proof.

## The repeated instance has a precise threshold

Fix M on b labels and let Q be the least worst-order expected cost
of finding its entire optimal basis exactly. Take m copies, N = mb,
with public successive weight ranges. At budget cm, if c > Q,
independent optimal algorithms finish within budget except with
probability exp(−Ω(m)), by bounded costs and Hoeffding. Abort at
the cap. If c < Q, we prove that every predictor has advantage at
most exp(−Ω(m)) on some order. Taking c = Cb proves the theorem.

As in the [cut proof](CUT_PARITY.md), finite minimax and a small
uniform mixture give a full-support distribution π on local orders
with optimal mean exact **basis** cost B > c. Draw orders independently.
Write q = 2^k. We use two facts about complex phases.

### One frequency

For independent uniform tags a on a single copy let

    Z = exp(2πi Σ_{x in G} aₓ / q),
    V_q(t) = E_a max_tree E_π [exp(−t D) |E_π[Z given leaf, a]|].

D is the depth. Trees can stop anywhere. Compare this to V_∞(t)
where each aₓ/q is replaced by an independent uniform real in [0,1].
For fixed t, V_q(t) tends to V_∞(t). Indeed each tree contributes
a continuous function of the real tags, a finite sum of absolute
values of weighted sums of phases. There are only finitely many
pruned trees. The grid average of their pointwise maximum converges
by Riemann integration. The maximum sits **inside** the tag average.

At t = 0 a tree earns one precisely when its phase is constant at
every leaf, by equality in the triangle inequality. Almost surely
the real tags give distinct phases to all different bases. For
each pair, conditioning on all but one tag in the symmetric
difference leaves at most a null set of collisions. Full support
therefore forces every maximising tree to solve the basis exactly.
The right derivative of the finite maximum at zero is −B, the
best derivative among these exact trees. The difference quotients
are bounded by b choose 2, so dominated convergence gives

    V_∞(t) = 1 − t B + o(t).

Choose a fixed t > 0 with exp(tc) V_∞(t) < 1. For some ρ < 1 and
all sufficiently large m, exp(tc) V_q(t) ≤ ρ. The order of limits
is essential. Fix the hard block, then the discount, then let the
tag alphabet grow. No uniform lower bound on phase gaps is needed.

Let A be the predictor's sign in {−1,1} and S the total winning
tag sum. For **every odd j** we have

    |E[A exp(2πi j S/q)]| ≤ (exp(tc) V_q(t))^m ≤ ρ^m.

To see this, fix tags and coins. Conditional on a transcript the
orders remain independent, so the absolute conditional mean of
the global phase is the product of local absolute conditional
means. Apply the discounted product induction of the cut proof
and remove the discount at depth cm. Finally average over tags.
Multiplication by odd j permutes residues modulo q, so all the
local averaged values are exactly V_q(t). This holds even when
the algorithm tailors its comparisons to the original tags.

### From frequencies to the requested bit

Write f(s) = +1 on residues below q/2 and −1 on the rest.
Since f(s+q/2) = −f(s), the even Fourier coefficients vanish.
Every odd coefficient in the normalised expansion has magnitude

    4 / (q |1 − exp(2πi j/q)|) ≤ 1 / min(j,q−j),

by summing a geometric series and using the chord bound for sine.
Thus for slowly growing k we could simply sum the bounds. For
arbitrary k retain only frequencies with min(j,q−j) ≤ L,
where L = 2^m. Their absolute coefficients sum to O(1 + log L). The
discarded squared coefficients sum to O(1/L). The residue S is
uniform because the basis is chosen independently of the tags
and has positive size (otherwise Q = 0). Parseval and Cauchy–Schwarz
therefore bound the discarded contribution even for a tag-dependent A.
Altogether

    |E[A f(S)]| ≤ O((1+m) ρ^m + 2^(−m/2)).

This bounds twice the average advantage and proves the claim.

## Fixed alphabets and what is still missing

For fixed k the very same threshold on copies is the minimax
expected cost of computing the **exact residue** with public random
tags. In the derivative argument keep V_q throughout. Its derivative
at zero is minus the mean of the optimal exact residue costs for
the given prior, since distinct residues have distinct phases.
Use minimax on menus indexed by tags. The upper side adds exact
residues from the copies. As in the cut proof, fixed residue is
equivalent to separating every pair of different colours in the
possible-exchange graph. A single swap between different colours
changes the residue, and all consistent orders are swap-connected.

So a predictor for a fixed alphabet buys exact separation by that
alphabet. Growing alphabets give the full result. We have no proof
that the two-colour guarantee alone suffices. Nor do we have a
linear-cost predictor for the growing alphabet. In particular
learning successive binary digits by a new linear-cost pass per
digit loses exactly the uniform cost bound needed here.

[Lean](../../LinearMatroid/CarryBit.lean) verifies the half-period
sign flip, the odd-multiplier shift and injectivity modulo powers
of two. The analytic estimates, probability and comparison reduction
are written proofs.
