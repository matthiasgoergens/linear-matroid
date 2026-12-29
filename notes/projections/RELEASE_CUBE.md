# One sample competes with hidden choices of rows

[Ordered release tests](ORDERED_RELEASE.md) learn a different pool of competitors for each candidate and can reuse any subset in the next pass.

[Screening projected ranks](RELEASE_SCREEN.md) chooses among many reference bases and hidden row sets before solving one release.

[Short explanations](SHORT_RELEASE.md) pay for constant-rate sampling inside a hidden contraction using only the shortest price per winner.

Fix a reference basis B on n labels, with strict cheap-first order.
For X ⊆ B contract B − X, keeping every outsider. Write F(X) for
the free greedy answer and

    d(X) = |F(X) − B| = |X − F(X)|.

Here is an algorithm for picking the rows to keep **without knowing X**.
It has an exact change-of-measure formula. In particular it can use
a favourable contraction even if recognising that contraction would
be expensive.

Draw a Bernoulli p sample S of the rows, 0 < p < 1. Solve F(S) once.
Certify i if i wins in F(S+i). For sampled i just check F(S).
For the others use the [one extra release](RELEASE_OVERLAP.md)
batch of cocircuit minima at (B − S) ∪ F(S). Write W for the
certified rows, Z = B − W. We can also keep the other certified
winners of that batch. None are needed in the bound below.

**Theorem.** On every order W consists of true winners and

    E|W| ≥ max_{X ⊆ B} (|X| − d(X)/p).                       (1)

For any fixed X, including a choice made knowing the whole order,
and any 0 < a < 1,

    Pr[ |Z ∩ X| ≥ a|X| and d(X) ≤ pa|X|/2 ]
       ≤ exp(−pa|X|/8)                                     (2)

when X is nonempty. More generally for any fixed finite menu of
L ≥ 1 choices and t ≥ 0, with probability at least 1−exp(−t), simultaneously

    |Z ∩ X| ≤ (3 d(X) + 2 ln L + 2t)/p.                    (3)

No menu is needed by the algorithm. The tail statements concern
the same sample, so a choice *after* sampling from a short menu is
allowed in (3). We prove a sharper likelihood bound below.

## Comparison cost and the rank application

Write H = 1 + log* n and P = H log₂³(2H). With the
[single prediction repair](../repair/REPAIR_FRONTIER.md) using
[FLOOD](../general/FLOOD.md), the expected cost is O(n + p|B| P).
Indeed the empty mask misses |S| winners in the training problem.
The final minima batch costs expected O(n). The random sample is
independent of any comparisons used to choose B.

In particular take p = 1/P, adjusting the constant for small n.
At linear cost this certifies a linear number of winners whenever
some linear-sized X has d(X) ≤ |X|/(2P). There is no requirement
that X contain most rows. Even d(B) can be linear. For instance,
take a direct sum of two equal uniform problems with two complementary
bases apiece. In the first put just h outsiders before all the rows
and the remaining outsiders last. In the second put all outsiders
first. The first block of m rows has d(X)=h while d(B)=m+h.

For the [rank cover](../batches/SUBMODULAR_PIVOT.md), let N(X) consist of all
cheaper fundamental neighbours of rows in X outside B. Then

    d(X) ≤ r_{M/(B−X)}(N(X)).

Indeed the remaining outsiders are spanned on arrival by cheaper
rows in the projection. This lets us compete with the rank charge
**after discarding exactly the unwanted rows**, with no fixed
preliminary contraction or forecast. The actual charge d(X) can be
smaller. If all outsiders lie between the last two rows of a
uniform basis, N(B) can span the matroid while d(B)=1.

There is a price. At linear comparison cost the multiplier P grows.
[Submodular pivot descent](../batches/SUBMODULAR_PIVOT.md) allows a constant
multiplier with a fixed contraction. Achieving (1) at a sufficiently
small **constant** p in linear comparisons without buying the whole
projected solution would be stronger. Even then one would need
profitable benchmarks on the instances left by other methods.

## The lost rows pay for every hidden benchmark

Releasing more rows only shrinks the contracted set in each greedy
test. Thus F is increasing and F(B) contains every reported winner.
For every sample and every X,

    |S ∩ Z ∩ X| ≤ |(S ∩ X) − F(S ∩ X)| = d(S ∩ X) ≤ d(X).     (4)

Indeed all sampled misses still lose on releasing just S ∩ X, and
outsider wins persist under further releases. The event i ∈ Z does
not depend on the coin of i. Taking expectations proves (1).

There is also a fractional version. Suppose a family of unknown
sets X has nonnegative coefficients c_X with Σ_{X containing i} c_X
at most one for each row. Then

    E|W| ≥ Σ_X c_X (|X| − d(X)/p).

Simply sum the individual bounds for E|W ∩ X|. All these benchmarks
can overlap and depend on the true order. No choice of the sets,
their weights or a partition is part of the algorithm.

## The exact law

Fix all coins outside X and vary the rate inside X only. Let
z = |X ∩ Z| and k = |X ∩ S ∩ Z|. For any function h of Z and
any 0 < q < 1,

    E_p [h(Z) (q/p)^k ((1−q)/(1−p))^(z−k)] = E_q h(Z).     (5)

In particular the multiplier has mean one. The coins of missed
rows need not be independent conditional on the miss set.

**Why only misses appear.** If i wins in F(S+i), toggling i's coin
preserves the *entire* Z. For every j it still wins in F(S+i+j).
Contracting a greedy winner removes just that winner from the
answer, by monotonicity and the unit size difference. Thus every
other self-nomination has the same result with or without i.

Consequently, fixing Z and the sampled bits on X ∩ Z leaves the
other coins in X completely free. Each nonempty such class is a
Boolean cube of probability p^k (1−p)^(z−k). Dividing its probabilities
under the two rates proves (5). The same proof permits individual
rates per row, by taking the product of the corresponding likelihood
ratios over just the missed rows.

For (2) choose q=p/2. The log multiplier is at least

    (z−k)p/2 − k ln 2

but a sharper convenient estimate uses
ln((1−p/2)/(1−p)) ≥ p/(2−p), from ln(1+x) ≥ x/(1+x).
On k ≤ pz/2 this gives log multiplier at least
pz(1−ln 2)/2 ≥ pz/8. Apply (4) and Markov's inequality.
For (3) the simpler estimate gives log multiplier at least
pz/2 − (1/2+ln 2)k. Apply Markov and a union bound.

[Lean](../../LinearMatroid/ReleaseCube.lean) proves the stability of the
rank tests and (5) by induction on the sampling tree over rational
rates, including the normalisation. It uses no independence
assumption on the resulting tests. The algorithmic deductions and
real logarithm estimates above are written proofs.
[Exhaustive checks](../../scripts/check_release_cube.py) verify (4), stability and
the law of Z for all 7,680 orders and representations [I₂ | A]
with three additional binary columns, including loops and parallels.
