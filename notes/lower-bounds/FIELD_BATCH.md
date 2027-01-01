# How many decisions can share the field search?

[Scalar blocks](SCALAR_BLOCKS.md) transfer the batch tradeoff to strictly balanced binary matroids.

[The first batch on arbitrary matroids](../general/FIRST_BATCH.md) gives a universal upper bound and a second lower bound from local records.

Use the [scrambled field prior](FIELD_REPORTS.md) with q a power of
two and n = q³. The player names s distinct labels of its choice
and predicts membership with at most s/10 expected errors. The
number of guesses is fixed, the comparisons can be adaptive and
randomised, and structural work is free.

**Batch tradeoff.** For 1 ≤ s ≤ n the optimal expected comparison
count lies between

    Ω(√q + √(s/q))    and    O(√(q log q) + √(s/q)).             (1)

In particular the rate is sharp for s ≥ q² log q. The first search
already pays for q² log q guesses. At s = 1 this saves a factor of
√log q over the earlier upper bound. For s ≤ c n with some absolute
c > 0 the upper algorithm can simply name winners, with probability
at least 0.999 that **all** the reports are correct.

This example shows why amortisation matters in the winner game.
At a fixed comparison price the [earlier lower bound](FIELD_REPORTS.md)
rules out report caps o(√q), even allowing abstention. A cap of
O(√(q log q)) suffices for positive expected score here, with the
constant depending on the price. Indeed use a sufficiently large
constant times √(q log q) winners. The second term in the upper
bound is then negligible, and the expected gain before pricing
comparisons is at least (1−128/1000)s.

## A quadratic limit on how many labels can become predictable

Recall that the digits are independent uniform permutations of the
three coordinates of Ux for a hidden invertible matrix U. Greedy
selects labels with digit sum at most 3q/2−2. A mandatory batch with
error rate at most 1/10 gives one such guess by uniform subsampling,
so the first lower bound already follows from the collision argument.

For the other term we can give the player U for free. Fix private
coins and consider any leaf at depth t. Each comparison of distinct
labels restricts **just the first coordinate where the two transformed
vectors differ**. Call its two field values touched in that coordinate.
The three counts a,b,c of distinct touched values sum to at most 2t.
At the leaf each permutation is uniform subject to the comparisons
in its coordinate, independently across coordinates. This is because
the constraints for following a fixed path are a product.

An untouched symbol has exactly uniform digit rank. Indeed any
relative order of the touched symbols is independent of the positions
they occupy in a random permutation. With two untouched coordinates,
the conditional error of either guess is at least 1/8 by the
[two-digit triangle](FIELD_REPORTS.md#the-first-collision).

At most q(ab+bc+ca) ≤ 4qt²/3 labels have two or more touched
coordinates by invertibility. If e is the error count then

    s − 8 E[e | leaf] ≤ min(s,4qt²/3) ≤ 2t√(sq/3).

Average before using the error budget. This gives the desired bound
on **expected** depth, without needing a second moment or a depth cap.

## Reading a linear form from comparisons on two lines

Choose any nonzero v. Let f be the first row of U nonzero on v,
and put g = f/f(v). Comparing parameters t on the line x+tv reads
the order of

    π(t+g(x)),       π(z) = σ(f(v)z),

where σ is the permutation of this coordinate. Earlier digits are
constant along a line. They can differ between lines. We never
compare across them. We want g evaluated on the three coordinate
vectors, without sorting a line or learning π.

For each x use the two lines through zero and x in direction v.
Their orders differ by the unknown offset u = g(x). Write

    b(t) = [π(t) < π(t+1)].

The two lines give b(t) and b(t+u). In characteristic two,
b(t+1) is the opposite bit, and there is one independent fair bit
per unordered pair {t,t+1}. The latter follows by independently
swapping the symbols of any chosen pairs in a uniform permutation.

Choose a binary linear subspace H containing 1 of size L, the least
power of two at least 16 log₂ q. Work for sufficiently large q.
Complete it to a direct sum H ⊕ A ⊕ B of the field as a binary
vector space, with A,B dimensions differing by at most one. Read
all first-line bits on H+A and all second-line bits on H+B. Only
one comparison per pair is needed, for a total O(√(qL)).

For every proposed offset d, check b(t+d) = b(t+u) wherever the
two bits were read. The tested t form one whole coset of H since
the A and B components are fixed by the two domain requirements.
The true offset always passes. Write w = d+u for a wrong offset.

* For w = 1 every test fails.
* If w is outside H, the two cosets are disjoint. The L/2 independent
  pair orientations on one must agree with prescribed orientations
  from the other, with probability 2^(−L/2).
* Otherwise w acts within the coset, pairing its L/2 unordered
  symbol pairs by a fixed-point-free involution. Each of L/4 disjoint
  pairs of bits has one required parity. The probability is 2^(−L/4).

A union bound over d gives failure probability at most q^(−3).
All enumeration after reading the bits is uncharged. No independence
between the different offset tests is required.

Apply this to the three coordinate vectors. For the second form
choose the first public nonzero direction in the kernel of the
first recovered form. Its first active row is fresh. Two such forms
are independent. To bound failure, condition on U and analyse the
directions chosen with earlier forms magically correct. They then
depend only on U. A first failure must fail one of these six tests.
This avoids any assumption of uniform permutations after conditioning
on earlier success. On ambiguous offsets or invalid forms one may
report arbitrary guesses.

## Turning two forms into a large batch

Set k = ceil(√(s/q)). For each recovered normalised form, keep its
line direction v. On the line through zero, select the k best of
Ck distinct field parameters fixed in advance, using linear selection.
Here C is a sufficiently large absolute multiple of eight. Assume
Ck ≤ q. On the ideal directions just described, the number of these
parameters with digit below q/8 has mean Ck/8 and variance at most
Ck/8 by sampling without replacement. The probability of obtaining
fewer than k is at most

    (C/8) / ((C/8−1)² k).

For instance C = 65536 makes the sum of these two probabilities
less than 0.0003. This bound can also be made arbitrarily small by
increasing C. Analyse the ideal directions unconditionally, adding
the earlier failure probability.

Find all labels whose two normalised form values are in the two
selected sets. Each pair of values has exactly q preimages, giving
qk² ≥ s labels. On success the two digits below q/8 force a win
whatever the third digit is. Report any s of these. The bill is
O(√(q log q) + k). This covers s ≤ cn for fixed sufficiently small
c and all sufficiently large q.

For larger s recover the third form by the same method in the common
kernel. On each of the three lines partition the q parameters into
128 consecutive equal-sized buckets by linear selection. Predict
membership by the sum of the lower digit endpoints. An error apart
from form recovery requires the true sum in a band of width 3q/128
above the cutoff. Fixing the first two digits leaves at most 3q/128
possibilities for the last, so this affects at most 3n/128 labels.
Take a uniform sample of s labels without replacement to retain the
same expected error rate. The cost O(q) is O(√(s/q)) in this regime.
Bounded sizes throughout can use direct sorting with adjusted constants.

## Scope and checks

The upper bound exploits independent random symbol orders. It is
not a guarantee for arbitrary weights on the evaluation matroid.
The [exact line decoder](FIELD_REPORTS.md#exact-recovery-shares-the-searches)
costs Θ(q log q) on the original promise, even though allowing
constant error on all labels costs only Θ(q).

[Lean](../../LinearMatroid/FieldBatch.lean) checks the counting
inequality, its linearisation for variable depth, the small-digit
cutoff and the parity probability for independent bit pairs. The
probabilistic conditioning and field reductions are written proofs.
The [line test](../../scripts/check_field_batch.py) checks the complete
orientation distribution on eight symbols, and recovers random
offsets from two comparison lists on larger fields.
