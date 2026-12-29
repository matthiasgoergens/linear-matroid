# When predicting a basis requires almost identifying the row

[Small projections](ROW_PROJECTIONS.md) reduce the cost of identifying the row to Ln + o(n) using any t = o(n) labels at a suitable size t. The same tables resist parity queries about their row numbers.

Suppose expected linear comparisons fail. Fix **any** positive integer
L and any constant 0 < δ < 1. There are arbitrarily large matroids on
n labels with a public table of exactly K = 2^(Ln) distinct orders,
satisfying the [same separation test](SEPARATED_ORDERS.md) with b = 2^L.
The hidden row is uniform. The following hold on the **same tables**.

* Every label has prior winning probability in [1/12,11/12].
* Ask adaptive pair questions. At a leaf with **at least n¹² rows**
  consistent with the answers, guess any number q of distinct membership
  bits with e mistakes. Abstain elsewhere. For every strategy of mean
  cost c, with **no depth limit**,

      E[q − 12e] ≤ o(1) c.                                     (1)

  Even a single profitable guess counts. The rate tends to zero uniformly
  in the strategy as the tables grow for fixed L,δ.
* Write p for the vector of prior membership probabilities, p' for
  the posterior and A for the event of at least n¹² consistent rows.
  Then

      E[1_A ‖p'−p‖₂²] ≤ o(1) c.                                (2)

In particular a solver that is always right, even just on this table,
needs **(1−o(1)) Ln expected comparisons**. Identifying the row itself
costs at most Ln + 2n in the worst case. For arbitrarily large fixed L
the ratio approaches one. For a table of this size without the matroid
structure, a hidden bit string could of course be very hard to predict.

**A sufficient target for linearity.** Find one L and one positive rate
such that on every sufficiently large table satisfying these public
restrictions some experiment of positive cost beats (1) or (2) at
that rate. No need to identify which guesses are right. Conversely
a sequence with (1) for arbitrarily large L disproves linearity.
An exact linear solver would already beat (1) for sufficiently large
L by truncating well before Ln, as shown below.

## Why a small list is necessary

There is no need to run a long experiment to test these inequalities.
Stop when the number of possible rows first drops below n¹² and ignore
the result there. This keeps all the large leaves and can only save
comparisons. Random coins can be fixed for the analysis.

At depth at most D = Ln − ⌈16 log₂ n⌉ the probability of stopping
with a small list is at most 2^D n¹²/K ≤ n⁻⁴ by counting leaves.
Thus (2) holds even without the indicator up to this depth, absorbing
n⁻³ for a tree asking at least one question. A zero-question tree has
zero movement. The same argument works for (1). In particular for
**each pair comparison** with outcome indicator Y of positive variance,

    Σᵢ Cov(1[i wins],Y)² / Var(Y) = o(1).

This is the conditional mean formula for binary Y. The conclusion
extends to adaptive experiments all the way up to D with the cost
factor in (2). A one-question bound by itself would be inadequate
even on [binary matroids](AFFINE_ORDER.md).

An exact solver of mean cost at most Ln must finish on a large leaf
with probability o(1) by (1), reporting q=n there. Its probability of
finishing on a small leaf by depth D is at most n⁻⁴. Hence it pays at
least D with probability 1−o(1). A solver of larger mean already
satisfies the claimed lower bound. For the upper bound insert labels
in ID order using the conditional probabilities of the insertion gaps.
A gap of probability p has an alphabetic code of length at most
⌈−log₂ p⌉+1 by taking the dyadic cell of that depth containing its
interval midpoint. It fits since its length is at most p/2. Each
branch is a comparison against a previously placed label. On a table
row the probabilities telescope to 1/K, giving the bound.

## Keep the local price after discarding exceptional orders

Take the [local record](LOCAL_RECORD.md) sequence on m labels with
comparison price a tending to zero, d = 0.1735 and η = 0.001. For a
law π write W for the sum of membership variances and V for the
minimum expected Hamming loss plus a times mean comparisons.

Use the [neighbourhood removal](SEPARATED_ORDERS.md#proof) with
separation tolerance δ/2, b streams and mass threshold 2^(−6Lm).
There are at most 2^(6Lm) centres. The same singleton bucket extraction
costs O_{L,δ}(m) and certifies at least δm/4 labels on the removed
union. Hence its mass ρ is **O_{L,δ}(a)** by the record certificate
bound. Condition on the rest to get law P. No centre now has a close
neighbourhood of mass more than 2 · 2^(−6Lm).

An additive O(ρm) loss is too much for one guess. We restore a
comparison price at a conditional state. Consider all deterministic
comparison trees on the original labels. At a leaf remove q labels
by any mix of deletion and contraction, guessing their bits arbitrarily.
Decode the remaining bits by the exact greedy answer of the resulting
minor. Let Δ be the total Hamming distance of this decoded mask from
the original answer. Let W' be the sum of variances of the minor
answer under the conditional law there. Optimise the following under P,
with β = √a and d' = 0.170,

    d' E q + η(W − E W') − E Δ − β E comparisons.               (3)

Stopping immediately with the unchanged problem gives zero. There
are finitely many trees after omitting repeated questions, with fixed
default actions on impossible branches.

On the original record law every such policy satisfies

    d E q + η(W − E W') ≤ E Δ + a E comparisons.                 (4)

Indeed follow it by an optimal predictor on the minor, using its
induced prior. Its V is at most d times its size plus η W' by the
record ceiling. The triangle inequality and the parent equality
V = dm + ηW give (4).

Apply (4) to the optimiser **capped for analysis only** after
⌊m/a⌋ comparisons, taking the unchanged problem on timeout. This
bounds the cost even on removed orders. Under P the capped tree
satisfies (4) with additive slack at most 3ρm/(1−ρ). Indeed W is at
least its within-group average. At a leaf, mixing the two groups
increases W' above its within-group average by at most m times the
conditional removed probability, by the two-group variance formula.
The removed group's W' is at most m/4 and its Δ and priced cost
each at most m. This gives the stated slack on dividing by 1−ρ.

Write c for the original optimiser's mean cost on P. In the reward d E q + η(W − E W') − E Δ,
capping loses at most (d + η/4)m times the timeout probability.
That probability is at most a c/m by Markov, so the loss is at most
a c. Thus the uncapped optimiser satisfies

    (d−d') E q + (β−2a)c ≤ 3ρm/(1−ρ).

So E q = O_{L,δ}(am) and c = O_{L,δ}(√a m). Choose a positive leaf
with q=o(m), depth o(m) and P-mass at least 2^(−m). Such leaves
carry probability tending to one by Markov and the binary leaf count.

Let n=m−q and Q be the conditional order law on this minor. For
**every** continuation using those labels and ending in another
minor with guesses, optimality gives

    d' E q + η(W − E W') ≤ E Δ + β E comparisons,              (5)

now with all quantities measured from Q. Indeed append the continuation
at that leaf and compose the two minors. The variance changes telescope,
removed counts add and total decoding distance is at most the sum
of the two distances. A strict violation improves (3).

Any centre order on the n labels extends to the original labels.
On any common subset the sum of the two nullities can increase by
at most q under the minor operations, since contractions cost at most
one each in primal rank and deletions at most one each in dual rank.
Hence a violation at δn implies an original violation at δm/2. Its
conditional probability is at most 2^(m+1−6Lm), even after the
adaptive choice of leaf.

## Pass to uniform rows at every large leaf

For a comparison tree on Q let B be the mean squared movement of
the marginal vector. In (5) make guesses, contract predicted winners
and delete predicted losers. The [spill bound](BATCH_SPILL.md)
changes at most e other answers. Variance is 1-Lipschitz in a bit
probability, so W − E W' ≥ B − E e. Therefore

    170 E q + B ≤ 2001 E e + 1000 β c.                        (6)

For movement alone use no guesses. For a full mask W'=0 and
Δ=e, so the prior majority mask has at least 0.170n expected errors.

Sample K independent rows from Q. The preceding neighbourhood bound
times K² tends to zero, so with high probability the table is separated
and has no duplicates. Write P* for its empirical law.

Simultaneously for every conjunction S of pair outcomes with
K P*(S) ≥ n¹², its mass under Q agrees to relative error O(n⁻³)
and **every** conditional winning probability agrees to absolute
error O(n⁻³). Indeed there are at most 3^(n²) conjunctions. For
each with expected count below n¹²/2 the chance of reaching n¹²
is exp(−Ω(n¹²)). Otherwise the relative count tail at n⁻³ is
exp(−Ω(n⁶)) by the binomial Chernoff bound. Given the count,
the rows inside are independent draws from the conditional law
when read in occurrence order. The same exponential bound applies
to each bit by the bounded-variable tail inequality. Union bound
over all conjunctions and bits. Fix a table passing both tests.

Stop a table strategy on first falling below n¹² rows, retaining
its original large leaves. Every internal node is large. Since cost
is the sum of internal masses, its Q cost is at most twice the
original table cost. This works even for trees designed from the
table. The small leaves need no probability approximation.

For (1) discard guesses at leaves of nonpositive conditional table
profit. At any remaining leaf let u and v be the conditional expected
errors under Q and P* respectively. We have u ≤ v + q/100000 for
large n and 12v ≤ q. Hence

    166(q−12v) ≤ 170q − 2001u.

Use at most twice the Q mass on every retained leaf, abstain on
the rest, then apply (6). This gives (1), including zero cost.
For (2) the squared movement at each large leaf differs by O(n⁻²)
between the two laws, including the change of prior. Apply (6) with
no guesses and bound the table mass by twice the Q mass. The additive
O(n⁻²) is absorbed into o(c) for a deterministic tree asking at
least one question. With no questions movement is zero. Conditioning
on coins proves both bounds for randomised strategies.

## What still has to be shown

The empirical argument gives no control on tiny leaves. Those leaves
can contain a single row. The unresolved task is to exploit matroid
structure to get a profitable experiment while the hidden row is
still among many possibilities, or to construct tables that resist
all such experiments. The implications above do not assume a solver
can recognise a correct guess.

[Lean](../../LinearMatroid/TableCutoff.lean) checks the cleanup arithmetic,
leaf reward comparison, binary-tree transfer of charges and the final
mean cost inequality. The record, conditioning, concentration and
selection of the hard leaf are written arguments.
