# Which part of a random minor should we keep?

Take a strict cheap-first order and a reference basis B. Let G be the
minimum basis and d(B,G) = |B − G|. Suppose we freeze each label to
its membership in B independently with probability u, then optimise
exactly subject to these constraints.

* Freezing only insiders leaves exactly a binomial number of mistakes
  with parameters d(B,G) and u. The dual statement holds for outsiders.
* Freezing both sides can leave almost **twice** that expectation.
  The sharp worst-case factor is 2u for 0 < u < 1, even on graphs.
* Keeping just the **free winners** of an insider-only step has a
  useful stability property. A change of k rows in the reference
  basis changes at most uk winners in expectation under a coupling.
  All reported winners remain correct.

These are statements about the information yielded by a solve.
The cost of the solve is the remaining problem.

## Releasing rows in stages

Write H(I) for the free winners after contracting I, with all
uncontracted labels available. If I is independent, the lifted answer
is I ∪ H(I). We also use H on dependent sets, without lifting.
If I ⊆ J then H(J) ⊆ H(I) by the greedy rank test. In particular
H(I) ⊆ H(∅) = G. The only errors in a lifted answer are frozen
wrong rows, proving the binomial claim.

Release S ⊆ B. Put R = B − S, F = H(R), A = R ∪ F. Now release
T ⊆ A. Put I = R − T and W = F − T. Then

    H(A − T) = H(I) − W,
    (A − T) ∪ H(A − T) = I ∪ H(I).

Indeed W ⊆ F ⊆ H(I). Keeping W frozen cannot change the lifted
answer because it already contains W. This works for adaptive T.

Thus successive independent releases of rates s and p have exactly
the same lifted output law as one release of rate s + (1−s)p.
Even the free output can be tracked. If μ(B,x,p) is the chance
of reporting x free at rate p, then

    E_A μ(A,x,p) = μ(B,x,s+(1−s)p) − (1−p) μ(B,x,s).

The subtracted term is the probability of reporting x in the first
step and keeping it frozen in the second. For a fixed first step
and x outside F, the next release only needs to cover the remaining
rows of some original witness for x. Here a witness is any D ⊆ B
with x ∈ H(B − D). This is one way to shorten witnesses for the
[release tail bound](RELEASE_TAIL.md). An exact first solve costs
comparisons and cannot be assumed free.

## What if we only guess the checkpoint?

Suppose we replace A by any basis D at distance k. Pair common rows
with themselves and pair the remaining k rows arbitrarily. Freeze
each pair together with probability u, independently across pairs.
This is a coupling for analysis. Running the algorithm on D does
not require knowing A or the pairing.

If I is the common frozen part and j exclusive pairs freeze, both
free answers are subsets of H(I) of size |H(I)| − j. Hence each
misses at most j elements of the other. Here j has law Bin(k,u).
For **every** target set X, the expected number of hits falls by at
most uk. In particular the displayed visibility formula still gives
a lower bound on total visibility in X after subtracting u E k,
even for guesses depending on the first solve, given fresh coins.
The factor u is tight. In a rank-two uniform matroid take bases
{a,c} and {b,c} in order a < b < c. Whenever the exclusive pair
freezes, the free answers differ by one.

There is also a version with no basis guess. For any proposed pool
W, even dependent, the exact number of missed winners **outside W**
when we additionally contract W is

    |H(I) − (W ∪ H(I ∪ W))| = r(I ∪ W) − r(I) − |W ∩ H(I)|.

This follows by containment, disjointness and |H(J)| = r(E) − r(J).
In particular if F ⊆ W, the loss outside the pool is at most
r(I ∪ W) − r(I) − |F|. The rank terms require no weight comparisons.
A pool spanning many redundant labels can be cheap in this measure.
One still has to deal with the labels inside W.

## Two-sided release can split a single mistake

For two arbitrary starting bases B,D use the same freeze mask on
the entire ground set. First enforce only common frozen decisions,
and call the resulting optimum L. For either side, impose its
remaining frozen decisions agreeing with L first, at no cost in
distance. Each remaining constraint costs at most one exchange.
Indeed forcing a missing element swaps out the heaviest other
element of its fundamental circuit, and exclusion is dual, in the
current minor. Feasibility follows from the starting basis.

Every frozen label in B △ D disagrees with L on exactly one side.
By the triangle inequality the output distance is bounded by

    |frozen ∩ (B △ D)|  ~  Bin(2d(B,D), u).

Take D = G. Its output is always G. To see how close we can come
to the resulting bound, take a cycle b,c₁,…,cₘ,x and add m parallel
copies y₁,…,yₘ of b. Order the edges

    b < all y < all c < x.

Start with all c and x. The optimum has all c and b instead.
If x is forced and b is forbidden, a released y can displace a
released c. Now two edges are wrong even though weight improved.

More precisely, b is missing if frozen out or if released with
every starting edge frozen. One c is missing exactly when x is
forced, at least one c is released and some b or y is released.
No further c can be missing. Adding the probabilities gives

    u + (1−u)u^(m+1) + u(1−u^m)(1−u^(m+1))
      = 2u − 2u^(m+2) + u^(2m+2).

For each fixed 0 < u < 1 this tends to 2u. Direct sums scale
the example to any starting distance. Releasing less than half
the labels in expectation can therefore increase expected error.
At u = 1 the answer is unchanged. At u = 0 it is exact.

This rules out a uniform contraction argument for small simultaneous
releases followed by direct lifting. It leaves room for the
[one-sided completions](../exchanges/PROFILE_BUDGET.md), for alternating polarity
between steps, or for keeping certificates instead of a lifted basis.

## Verification

[Rebase.lean](../../LinearMatroid/Rebase.lean) proves the rank-test
containment, composition with any retained old winners, exact pool
loss and deterministic free-answer coupling inequality. The random
laws and the graph argument above are written proofs.
[scripts/check_rebase.py](../../scripts/check_rebase.py) tests the two one-sided identities
on binary matroids and checks the distance polynomial coefficient by
coefficient through m = 6.
