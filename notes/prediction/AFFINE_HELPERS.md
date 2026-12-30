# How much can fixed laminar helpers learn locally?

On the [affine binary example](AFFINE_ORDER.md), a linear number of
occurrences in fixed laminar trees gives vanishing average signal if
each label reads its own assigned answers. There is a sharp tradeoff.
Even pairs attain it. Allowing more readers per output improves
the bound by a logarithmic term.

## Model and theorem

Take odd m, n = 2^m, the binary degree-(m−1)/2 evaluation matroid
and the uniform affine order. Keys are the bit strings Ux+b in
lexicographic order. The invertible matrix U and the translation b
are independent and uniform. The target bit X_x is one precisely
when the key of x has a majority of zeros. In particular E X_x = 1/2.

Before the order is drawn, choose any collection of fixed-size
laminar quota problems, including lower and upper quotas. Each tree
uses distinct labels from the ground set. Labels can recur across
trees. Count **all** input occurrences, even those whose answers are
discarded. Let the budget be L. Assign each output membership bit
to at most f target labels, 1 ≤ f ≤ n. Allow x to use its whole assigned
vector Y_x and arbitrary public information. It can even read bits
for labels other than x. No comparison traces are supplied.

For 2n ≤ L ≤ n² the largest possible local posterior gain is

    Σ_x E (E[X_x | Y_x] − 1/2)² = Θ(n log₂(2+fL/n) / m).

The upper bound also holds below 2n. Gain never exceeds n/4.
In particular a constant advantage in average bit prediction requires
fL ≥ n^(1+Ω(1)), by Cauchy–Schwarz. The result allows independent
public coins by conditioning on them. For the upper bound we may
even give each decoder U for free, after fixing the trees.

This rules out one proposed use of the [two-witness test](../general/WITNESS_TRANSFER.md).
With L = O(n) and f = O(1), the sum of its scores D²/s for one designated helper
bit per label is O(n/m). Thus for any fixed ε > 0 only O(n/m)
labels can have conditional joint detection above 1/4 + ε. The
denominator in the full test is comparison cost, which can itself
be sublinear on this prior. The result concerns the route via a
linear number of individually informative answers.

## 1. Leading bits settle most outputs

Partition keys into B = 2^k buckets by their first k bits. An output
is ambiguous if it varies among **arbitrary** refinements of these
buckets, including orders outside the affine promise. Two distinct
labels collide with probability (n/B−1)/(n−1) ≤ 1/B, since U maps
their difference to a uniform nonzero vector.

**Claim.** The expected number of ambiguous output occurrences is
O(L B^(−1/3)). Only the collision bound is used here.

Compile each quota problem to a closed double-ended meld tree.
Use the [six-batch decomposition](../heaps/TWOPATH.md) at scale K.
For a tree with N > K labels it cuts the local arrivals into
O(N/K) disjoint groups of at most 2K labels each. Each group is
a path with its small side trees and at most one incoming live
bag. The cuts depend only on sizes. Indeed each closure except a
short one at a fork or the root consumes more than K fresh labels,
and the number of forks is bounded by the number of disjoint large
terminal subtrees. For N ≤ K use just one group.

Charge a group containing a collision in full. Its probability of
a collision is at most 2K²/B by a union bound. This costs at most
2LK²/B in expectation. A collision-free tree of size at most K
has no ambiguity at all.

For a collision-free group in a larger tree replace **just this
group** by its at most six batches. Its internal order is fixed,
so exactly the same replacement works for all refinements and
all incoming bags. Other groups can still have ties. The live size
at the entrance depends only on the original program. Each fresh
list in the replacement is a class of interchangeable labels in
the new program.

Here is why at most one label per fresh list can be ambiguous.
Two labels x,y arriving together, with x in an earlier bucket,
remain together until one is popped. Compare two refinements.
At each operation the histogram of live buckets is identical
across refinements, since a pop removes a key from a specified
extreme occupied bucket. Expand bulk pops into single pops.
If y is eventually popped as a minimum in the first run, x must
be popped as a minimum in the second. Otherwise, up to the first
of those two pops the first run still holds y and the second
still holds x. The first cannot pop y as a minimum, and the
second cannot pop x as a maximum. This is a contradiction.
The same implication follows by diminishing returns for clone
labels in a matroid. Thus two different buckets cannot both
contain ambiguous labels from the same fresh list.

This charges O(L/K) further occurrences. Take K = floor(B^(1/3)).
The exponent is only needed to make the bound decrease geometrically
in k.

## 2. Stop reading the translation separately for each label

Give the decoder U. For each x read b from the leading end until all
outputs assigned to x are determined by the buckets. Call this time
τ_x. The decision to stop depends only on the exposed prefix and U.
At depth m every key is distinct. Since an ambiguous occurrence can delay at most f decoders,

    Σ_x Pr(τ_x > k) ≤ min(n, O(fL 2^(−k/3))),
    Σ_x E τ_x = O(n log₂(2+fL/n)).

Conditional on U, the key of x is a fair bit string. At a prefix
of length j < floor(m/2), the difference between the two child
probabilities of a zero majority is at most the largest point mass
of a fair binomial with m−j−1 trials, hence O(1/√m) by the central
binomial estimate. Each step therefore gains O(1/m) in expected
squared posterior movement. Stop first at the earlier of τ_x and
floor(m/2). The increments are orthogonal by conditioning on the
previous prefix. Any further gain is at most Pr(τ_x > floor(m/2)),
which is O(E τ_x / m). The case m = 1 is immediate.

The stopped prefix determines Y_x. Conditioning only on Y_x cannot
increase gain. Summing proves the upper bound.

## 3. Pairs attain the bound

First ignore sharing. Set k = floor(log₂(L/n)), so 1 ≤ k ≤ m.
Partition the labels into cosets of a fixed k-dimensional binary
subspace V. Within each coset ask all pairs using rank-one uniform
matroids. Give each label only its own membership bits. The total
number of occurrences is n(2^k−1) ≤ L.

**The zero-based rank of x in its coset, written in k bits, spells
out k coordinates of the key of x.** Scan the rows of U in order,
retaining the rows whose restrictions to V increase the linear
rank. Exactly k rows are retained. On a coset, every skipped key
bit is an affine function of the earlier retained bits. It cannot
be the first difference. The retained bits run once over the
whole k-cube, so their lexicographic order gives exactly the
claimed ranks. The decoder need not know the retained indices.

Write Z = X_x − 1/2 and code a zero bit by +1 and a one by −1.
Conditional on U, the k retained signs are independent and fair.
Each has expected product with Z equal to

    β = binom(m−1,(m−1)/2) / 2^m = Θ(1/√m),

by conditioning on whether the other bits tie. The sum S of the
signs therefore has E[S²] = k and E[SZ] = kβ, also after averaging
over U. Since S is known from the assigned answers, Cauchy–Schwarz
gives E[E[Z | Y_x]²] ≥ kβ². This earns Ω(n log₂(L/n)/m) in total.

## 4. How to spend the sharing allowance

It remains to earn Ω(n log₂(f)/m) at cost 2n occurrences.
Taking the better construction then suffices since the two
logarithms add up to within a constant factor of the claimed one.

For large f let t = floor(log₂ f). Partition the labels into
cosets of a fixed t-dimensional subspace W. In each coset choose
its origin o and use every nonzero direction v from a fixed
k-dimensional subspace of W, where k = floor(t/2).
For each v compare x with x+v at x = o and at o plus each of the
t basis vectors of W. These pairs are fixed in advance. Assign the
answers to every label in the coset. There are at most f readers
and (t+1)(2^k−1) ≤ 2^t pairs per coset for sufficiently large t.
Bounded f is covered by the previous construction.

By [reading one subspace](AFFINE_ROUNDS.md#reading-one-subspace)
each direction reveals one affine coordinate function on the
coset, and exactly k distinct functions occur. To see this, scan
the linear rows of U, successively restricting the direction
space to their kernels. Each dimension drop exposes one row and
the exposed rows are independent on the direction space. The
answers determine these functions by interpolation, without
needing their indices.

For every x the decoder therefore knows the sum of k distinct
fair key signs. Conditional on U the indices are fixed. This
sum has second moment k and correlation k times the single-bit
correlation with Z. The same is true unconditionally. Projecting
onto the sum gives Ω(k/m) gain per label, as required.

For f = n one can take k = m − ceil(log₂(m+1)) instead. This
still uses at most n pairs and recovers all but O(log m) signs
for every label. Guess by their majority. The error probability
tends to zero since even the probability of a known margin at
most m−k is O((m−k)/√k) by the central binomial bound. This
also holds as an error fraction for every fixed affine order,
since as x varies the keys run through the whole cube.

Thus the very same O(n) pairs can give near-perfect prediction
when shared, yet only O(n/m) total gain when assigned to one
reader apiece. This is no lower bound on unrestricted optimisation.
Under the promise the [adaptive algorithm](AFFINE_ROUNDS.md)
even decodes every bit in O(m²) comparisons.

[Lean](../../LinearMatroid/AffineHelpers.lean) checks the clone
implication across different refinements, the injection into
batches for clone classes and the stopped binary-tree variance
calculation. The decomposition, probability bounds and matching
construction here are a written argument using the earlier
path theorem.
