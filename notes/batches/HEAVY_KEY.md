# A quadratic obstruction to signed rank forecasts

The [signed fit](SIGNED_SKETCH.md) cannot always be cheap, even
with a free modular vector, arbitrary real coefficients, the cost
of each coefficient **capped at one**, and constant error tolerance.
The obstruction is to a fixed grouping before comparisons. Selection
solves the examples themselves in linear comparisons.

**Theorem.** For all sufficiently large m divisible by 16 put R=m/2.
There is a matroid on m leaves and R more elements sharing a key x.
Write f for its grouped rank on the m+1 keys. If

    g = modular offset + Σ_j a_j r_j,

where the r_j are arbitrary matroid ranks on the keys, and
Δ_π denotes the vector of greedy increments, require

    E ‖Δ_π f − Δ_π g‖₁ ≤ (m+R)/2048.

Even for a particular distribution of orders described below,

    W = Σ_j min(1,|a_j|) rank(r_j) = Ω(m²).                     (1)

This is sharp. An exact formula on every order costs O(m²).

Two extensions hold simultaneously. Split x among t keys, t dividing
R, with equal numbers of occurrences. Replicate the entire matroid
d times by direct sum, identifying corresponding keys. Use the same
error fraction of n=d(m+R) occurrences. The lower bound is Ω(m²/t)
with absolute constants, sharp on the test orders. For instance take
t=1 and d=⌈√m⌉. Then the number of keys is o(n) but W is Ω(n^(4/3)).
This rules out even the capped linear budget for arbitrary grouped
ranks. It also refutes the stronger universal correlation condition
in [the LP test](SIGNED_SKETCH.md#what-would-refute-a-cheap-fit).
It leaves open choosing the grouping or making comparisons first.

## A bit for each of exponentially many sets

Let m=16k. Choose N=⌊2^(βm)⌋ sets A of 8k leaves each, pairwise
intersecting in at most 6k, for a sufficiently small absolute β>0.
Indeed, greedily taking half-sets and removing Hamming balls of radius
m/4 discards at most 2^(H₂(1/4)m) sets per choice from at least
2^m/(m+1) candidates. Here H₂ is binary entropy and the ball bound
follows by weighting each string at distance j by (1/4)^j(3/4)^(m−j).
Take β below 1−H₂(1/4).

Independently choose which sets get a cap of 7k. Reserve one set
uncapped. A leaf set is independent if its size is at most R and it
obeys every imposed cap. To check augmentation from I to a larger
independent J, at most one cap is tight at I, since two tight sets
would require at least 14k−6k = R elements. If one is tight, J has
more elements outside it than I. Any such new element works.
Write h for this rank. Every uncapped test set is independent, and
on a capped test set all subsets of size at most 7k are independent.
Thus the rank is R and on each A the last k of its elements either
all win or all lose, in any internal order.

Adjoin R independent new elements by direct sum and truncate back
to R. Give the new elements the heavy key, or split them as above.
For each A take one fixed leaf permutation putting A first, chosen
before the cap bits. Put the heavy keys either first or last, in a
fixed order. Choose A and the end uniformly. Take d copies as in
the statement. The **last minus first** difference of the leaf
increments on positions 7k+1 through 8k is the constant vector

    d b_A,       b_A = 1 if uncapped, 0 if capped.

The modular offset disappears. This gives Nk binary targets after
dividing by d. The expected fit hypothesis bounds the sum of absolute
errors on these targets, divided by N, by 2n/(2048d) < k/32.

## Expensive ranks can touch few positions

For one ordinary matroid on the keys, moving the t heavy keys from
last to first can only remove leaf wins. It removes at most t of
them, because the basis size stays fixed. Its difference vector on
every test is binary with at most t ones.

Clip the predicted values after division by d to [0,1]. Removing a
term of coefficient a changes these clipped values by at most
t min(1,|a|) in total per test, even when other coefficients nearly
cancel it. Fix a small constant δ>0. If W ≤ δm²/(512t), dropping
all terms of rank at least δm changes the clipped answers by at most

    t W/(δm) ≤ m/512 = k/32

per test. This is where clipping **before measuring the effect of
deletion** matters. The remaining small ranks must still approximate
the bits with mean absolute error at most 1/16.

## Cheap ranks cannot encode the bits

Choose δ so small that H₂(δ)<β/4. The number of possible matroids
of rank below δm on at most 2m keys is at most 2^(2^(βm/2)).
Indeed the list of independent subsets of size at most δm completely
specifies one, and there are at most 2^(2m H₂(δ)) candidate subsets.

There could be arbitrarily many tiny coefficients. For those of
absolute value below one their total absolute mass B is at most
W ≤ m² after ignoring zero ranks. Independently sample m⁶ terms with
replacement proportional to their absolute coefficients, giving each
the original sign and magnitude B/m⁶. Skip if B=0. At every coordinate
the normalised prediction before clipping is unbiased for the
previous one and has variance at most B²/(d² m⁶) ≤ 1/m². Clipping
is 1-Lipschitz, so some sample increases average absolute error by
at most 1/m. At most m² larger coefficients remain.

Threshold at 1/2. A wrong bit costs at least 1/2 before thresholding.
For sufficiently large m the mean bit error is below 1/4. Hence at
**one fixed position** in the last k, the resulting binary predictions
on the N tests disagree with the chosen b on fewer than N/4 tests.

Count all such prediction strings, without assuming the coefficients
have finite precision. Choose the position and an ordered list of at
most l=m⁶+m² small ranks. For a fixed list, thresholding linear
combinations of its columns on N tests produces at most
Σ_{i≤l} binom(N,i) patterns. Indeed the N affine hyperplanes in
coefficient space cut out at most this many open regions. Adding a
hyperplane splits at most as many regions as are cut out on that
hyperplane by the earlier ones, giving the binomial recurrence.
Equality at 1/2 can be resolved towards one by scaling all coefficients
slightly upwards without changing any strict decisions.

Thus the log₂ number of strings is at most

    log₂ k + log₂(l+1) + l 2^(βm/2) + O(l log₂ N) = o(N).

Their Hamming balls of radius N/4 cover at most
2^((H₂(1/4)+o(1))N) strings, fewer than the 2^(N−1) choices of b.
Pick an uncovered one. This proves (1) and the extended lower bound.

## Explicit signs for the correlation test

The same construction can make **every** ordinary rank a poor
correlate. Use independent fair bits b_A except for the reserved one.
On the k tested leaves put sign 2b_A−1 for heavy-last and its negative
for heavy-first. Give every other key an independent fair sign. Each
coordinate is centred by the fair choice of end. The expected inner
product with the target increments is d k times the fraction of ones
divided by two, at least d k/8 with high probability over the bits.

For a fixed ordinary rank the corresponding correlation is

    (1/(2N)) Σ_A (2b_A−1) v_A,

where v_A in [0,t] counts the changed wins on the k tested leaves.
The v_A are fixed before the random bits. Above rank δm the ratio
to rank is at most t/(2δm). Below it, the probability of absolute
correlation above t/m is at most 2 exp(−N/(2m²)) for large m:
the reserved term costs at most t/(2N), and the other independent
terms have moment generating functions bounded by
cosh(λv_A) ≤ exp(λ²t²/2). Apply the exponential moment bound at
λ=1/(mt). The count of small ranks allows a union bound. Thus
simultaneously the best absolute correlation per unit rank is
O(t/m), while the grouped increments earn Ω(n). The preceding
counting proof also succeeds with high probability, so one choice
works for both conclusions. Correlation alone would only address
the uncapped linear budget.

## Matching formula and actual comparison cost

Let H denote the t heavy keys. Use h on the leaves with loops on H.
For j=t,2t,…,R take the difference of the following ordinary ranks
on S, writing a=h(S minus H):

    min(j, a + |S ∩ H|) − min(j, a).

These are truncations with H respectively free and loops. Add all
differences to h and multiply by d. With no heavy key present the
answer is da. With all present the differences count the R−a integers
above a in blocks of t, giving dR. For intermediate prefixes with the heavy
keys last, all leaves are already present, so a=R and every
difference is zero. With them first, a=0 during their arrival, and
each added heavy key contributes dR/t as required. Thus the formula
is exact on the test orders at cost O(m²/t), and for t=1 everywhere.

For direct optimisation, select the cheapest R leaves. If they
violate a cap, there is only one violation. Select the cheapest 7k
inside that set and the cheapest k outside. This optimises with that
one cap and respects every other cap by the intersection bound.
The resulting leaf basis contains every possible winning leaf upon
adjoining the heavy elements, by persistence of rejection. Now select
the cheapest R among that basis and the new elements, using public
tie breaks. They are independent before truncation. Repeat the
decisions across identical copies. This takes O(m) comparisons on
**all** orders, even for split keys.

[Lean](../../LinearMatroid/HeavyKey.lean) checks the single-key change
bound from rank axioms, the weighted sum and cap arithmetic. The
counting, approximation and selection proofs are written.
[Finite checks](../../scripts/check_heavy_key.py) test augmentation, rank identities
and the selection algorithm on small cap families.
