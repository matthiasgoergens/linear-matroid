# Two witnesses for a lost winner

[Local laminar helpers](../prediction/AFFINE_HELPERS.md) have a sharp gain bound on the affine prior. Pairs attain it, and pooling the answers escapes it.

What would settle the linear-comparison question? Here is an equivalent
test using *other* greedy problems. The test is useful only if we find
cheap ones. In particular, necessity uses the target problem itself.

Fix a known matroid M. Minimise in an unknown strict order with public
tie breaking. Write M(p) for the greedy basis in order p. Unweighted
computation is free. At a set S missing x and y call xy **active**
if x raises rank over S but fails to raise rank over S+y. Equivalently
x and y are parallel nonloops after contracting S.

## Two simultaneous injections

Take any two orders p,q extending the same comparison transcript.
For each x in M(p) − M(q), write P and Q for its respective strict
prefixes. Find two partners by sweeping in opposite roles.

* Start with P and add labels in q order. At the first loss of x's
  marginal, call the arriving label y. The set just before it is
  S = P ∪ qBefore(y).
* Start empty and add only the members of Q, in p order. At the
  first loss call the arriving label z. The set just before it is
  T = Q ∩ pBefore(z).

The first sweep must lose x before reaching x itself since Q already
spans x. The second must lose it strictly after passing x since P
does not span x. Thus both partners are after x in p and before x
in q. Both sets are ideals of the transcript and both endpoints of
each active pair are available there. For example T contains every
predecessor of x because x precedes z in p, and every predecessor
of z because z precedes x in q.

**All the y's are distinct, and all the z's are distinct.** In each
grid, transposing the row and column and interchanging the orders
preserves the set and the active pair. The marginal of a fixed
column label can drop only once in the transposed sweep. In particular
y wins in q and z loses in p. Neither partner belongs to the lost
set. The two injections can overlap, even with y = z.

The union grid is the [usual dot matching](../exchanges/INVERSION_MATCH.md).
The intersection grid gives the other direction without constructing
the dual matroid.

## Transfer from imperfect helpers

A helper N catches both witnesses if xy is active in N at S and
xz is active in N at T. Then

    x ∈ N(p) − N(q).

Indeed N accepts x over S ⊇ P and rejects it over T+z ⊆ Q.
Only these two inequalities are needed. Even an arbitrary decreasing
Boolean function of the predecessor set works if it passes those
two tests.

For example suppose a set W meets every pair active in M and inactive
in N at the **same** legal square. There is no condition on extra
exchanges of N. Then

    |M(p) − M(q)| ≤ |N(p) − N(q)| + 2|W|.

Each lost x outside W missed by the helper uses y or z in W.
More precisely the charge is |W ∩ lost| + 2|W − lost|. One can also
charge the two failed matchings separately, using only reversed edges.
This is asymmetric in M and N, unlike [signed recovery](CHANGE_COVER.md).

Given a mask A with a erroneous bits for N(q), choose a legal p
minimising the Hamming distance from N(p) to A. This costs no
comparisons. Then N(p) and N(q) differ in at most 2a bits, hence
M(p) misses at most a + 2|W| winners. Neither the errors nor W need
to be located. For one exact helper it is usually better to add its
answer to the transcript and use [the cover algorithm](../exchanges/FREE_SHORE.md).

More generally choose a fixed helper N_x for each x, compute only
its x bit, and allow separate exceptional partner sets L and R for
the union and intersection tests. If each lost x either transfers
or has y in L or z in R, its total charge is at most the number of
helper bits changing from one to zero plus |L| + |R|. Here the helper
vector need not have fixed weight. Fitting a mask as above costs up
to 2a changing bits. Fractional costs work too, by summing the two
injections. No one helper has to describe all exchanges of M.

## An equivalent test for the general problem

Fix **any prior** on strict orders. For each label x let u be its
winning probability in M and v = u(1−u). Write V = Σ v. For this
test consider priors with V > n/192, as in the
[posterior criterion](../prediction/POSTERIOR.md).

Choose helpers N_x before seeing the input, possibly using the prior.
One deterministic comparison experiment reveals their selected bits
on the support of the prior. Charge its entire expected cost C > 0.
For each x put

    t = probability the helper accepts x,     s = t(1−t),
    h = probability x is lost and both witnesses are caught,
    D = max(0, h − v s).

Here p and q are independent samples from the prior. They are for
analysis only. Neither the sweeps nor the witnesses have to be
computed by the experiment.

**Criterion.** Exact Las Vegas linear comparisons on arbitrary
matroids are equivalent to the existence of an absolute c > 0
such that every such prior admits an experiment with

    Σ D²/s ≥ c C,                                         (1)

where constant bits contribute zero.

**Sufficiency.** For 0 < u < 1 let a,b be helper acceptance
probabilities conditional on target acceptance and rejection
respectively. Transfer and independence give

    h ≤ v a(1−b),      t = u a + (1−u)b.

Since t lies between a and b,

    a(1−b) − t(1−t) ≤ max(0,a−b).

For a ≤ b compare the factors directly. Otherwise write the
difference as (a−t)(1−t) + a(t−b). Hence D is at most the positive
part of the covariance v(a−b) of the two bits. For s > 0,
conditioning just on this helper bit moves the target posterior
mean by covariance/t on acceptance and by −covariance/(1−t)
on rejection. Its expected squared movement is covariance²/s.
Conditioning on the whole experiment can only increase this in
expectation. Sum over labels, with no independence needed between
labels. Equation (1) now pays for the experiment in the posterior
criterion, which gives exact optimisation by minimax and repair.

**Necessity.** Use M for all helpers. Fix the randomness of a linear
solver under the prior as in the posterior criterion. Now h = v,
s = v, and each nonzero term is v(1−v)² ≥ 9v/16. This gives (1)
since V > n/192 and C = O(n).

**What to look for.** On a linear number of labels with v bounded
below, catching both witnesses conditional on a loss with probability
at least 1/4 + ε suffices for any fixed ε > 0, at total cost O(n).
Indeed s ≤ 1/4. For biased helpers the threshold is just s plus
a fixed margin. A smaller experiment can pay its way on proportionally
fewer labels. A counterexample would have to drive the best ratio
in (1) to zero, including for adaptive experiments. Failure of one
family of helpers alone does not suffice.

For a concrete check, take a direct sum of rank-one triples under
uniform random order. For x in a triple choose one fixed neighbour
and use their rank-one pair. Conditional on a loss, y is the first
of the other two in q, and z is the first in p among those preceding
x in q. With probability 1/2 there is just one such label, and
otherwise the two choices agree with probability 1/2. By symmetry
the specified neighbour is both partners with probability 3/8.
Both squares are then active in the helper. All queries together
cost at most n comparisons. The helper need not even compare x to
its other competitor. This checks the sufficient direction on one
prior, not the universal quantifier.

[Lean](../../LinearMatroid/WitnessTransfer.lean) checks the intersection
sweep, both injections and legal squares, the weighted counting bound
(`budget`), the two-witness implication (`transfer`) and the rational
baseline inequality (`baseline`). The distributional argument and
application of the posterior criterion are written proofs.
