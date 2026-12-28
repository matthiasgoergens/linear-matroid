# Hiding a linear basis change from adaptive set extrema

The [single-query example](EXTREMA_PACKING.md#a-linear-difference-invisible-to-single-extrema)
has a loophole for adaptive queries. If the whole order of target
pairs is shared, ask for the minimum left target and the minimum
right target. They are partners. Their indices reveal the shift.

Here we put **individual labels** at the ends of the order.
On a known binary matroid with n labels partitioned into two bases,
there is a posterior coupling P,Q with the following properties.

* The shared information is obtained in expected O(n) comparisons.
* E |G(P) − G(Q)| ≥ n/72 for the greedy minimum bases.
* For any test making at most q adaptive set minima or maxima, its
  transcripts on P and Q differ with probability at most

      n⁻² + binom(k+2q,2q) · (q B)² / r                         (1)

  where r = 3^k, n = 12r+2, 1 ≤ q ≤ k and B = ⌈8(q+2) ln n⌉.
  Thus distinguishing with constant probability takes **Θ(log n)**
  queries.

Here distinguishing means obtaining different reports on the two
coupled orders. The marginal distributions are identical.

The tester knows the distribution and can choose arbitrary sets.
Use the same private coins on both inputs. Only the extremum label
is returned. The tester does not get the shared information itself.
This limits one way to apply [extrema packing](EXTREMA_PACKING.md).
It is no lower bound for unrestricted optimisation.

## The posterior

Use the [hidden translation](SHIFT_PAIRS.md#a-hidden-translation)
on 12r labels with r = 3^k, k ≥ 1. Add a separate rank-one summand
with two parallel sentinels, one per supplied basis, giving n = 12r+2.
Keep the mates first and the two selector groups around the targets
exactly as there.
For uniform d in the k-dimensional vector space over the field of
three elements, the early selectors have j = −s·d. In each selector
group use fixed label order. After the cheap auxiliary labels, the
target matroid is a direct sum of 2r parallel pairs

    L(i,c), R(i+d,c).

Hence **any** target order takes the earlier of each pair.

Independently of d partition the 4r target labels uniformly into
early, middle and late parts of sizes r, 2r and r. Use fixed label
order in each outer part. In the middle take the nonempty traces of
the pairs as blocks. Randomly order these blocks as specified below.
Give every complete middle pair an independent fair orientation.

Place the sentinels at the two group boundaries, cheaper sentinel
first. Learn d by O(log n) comparisons of selectors with a target,
as in the translation construction. Identify the three parts by
comparing targets to the two sentinels. Also learn the
middle block order using one fixed representative of each block.
None of these comparisons uses a middle orientation. Resampling
the order given this transcript therefore just rerandomises the
complete middle pairs.

Each of 2r pairs is entirely in the middle with probability
(2r−1)/(2(4r−1)), and then changes winner with probability 1/2.
This proves the distance bound. The O(log n) upper bound for testing
follows by learning d and querying a uniformly chosen pair, which
changes orientation with constant probability.

## Randomness needed in the middle

Put b = ⌈8(k+2) ln n⌉. We need the relative order on every set of
at most k b blocks to be uniform. We also want the entire block
order to be learnable in expected O(n) comparisons. Conditional on
the partition and shift, start with uniform permutations of the
blocks. Associate to each permutation a vector with one indicator
for each ordered tuple of up to k b distinct blocks, saying whether
it occurs in that relative order. There are at most (n+1)^(k b+1)
coordinates.

Keep the same mean vector with support at most one more than the
number of coordinates. Indeed if there are more positive weights,
the vectors are affinely dependent. Move the weights along that
dependence preserving the sum until one vanishes, and repeat.
This preserves every required marginal. The log support size is
O(log⁴ n) = O(n). Use [graph learning](../entropy/STAR_ENTROPY.md) on the
complete graph of representatives with the uniform support menu.
This proves the promised comparison cost. The actual distribution
on the support need not be uniform.

## Hide the pairing from small queries

Fix the tester's coins. At any node with more than B queried
targets, a minimum query hits an early target except with probability
at most (3/4)^B by sampling without replacement. For a maximum use
the late part. Union bound over at most n^q internal nodes of the
original tree. Except with probability at most n⁻², every such
large query has its target extremum determined by the outer parts.
Condition on any partition with this property. The shift is still
uniform.

Simulate the tester using an independent uniform order of the
individual middle labels in place of the hidden blocks. Use the
correct shift for selector answers. Track all middle labels mentioned
by small queries (at most B targets), at most q B labels in total.
Stop for analysis if two distinct tracked labels are partners,
even if mentioned in different queries. Large queries need no
tracking because of the outer parts.

Until this collision the simulation has exactly the correct law
for the common path on P and Q. Indeed for any fixed shift and
any collision-free path prefix the tracked labels are in distinct
blocks. All answers on that path depend only on their relative
order and the known outer and auxiliary data. The order is uniform
by construction, even for a path chosen adaptively: the event of
following a particular prefix is specified by the queries on that
prefix. Whether the next query creates the first collision is
determined before answering it. Thus the probability of a first
collision agrees as well. Without a collision no answer differs.

## Count complete paths at once

Now fix the simulated order of individual middle labels. Run the
simulation to completion, ignoring the stopping rule. Only the
selectors depend on the shift. At each node list the possible
answers in the order searched by that extremum, using two slots
for each queried selector, one in each selector group. In the
field of three elements the presence indicator for the early slot
of selector (s,j,c) is

    1 − (j+s·d)².

For the late slot use its complement. Other labels have constant
indicator one. The answer is the first present slot. Unfold the
tree using slots as branches even if two slots give the same label.

Order all reachable leaves lexicographically by these branch
orders. For each leaf multiply the presence indicators of its
chosen slots. This polynomial has degree at most 2q and evaluates
to one at a shift witnessing the leaf. At a shift witnessing any
later leaf it vanishes: at the first divergence the earlier slot
was absent. Thus these polynomials are linearly independent by
triangular evaluation. There are at most binom(k+2q,2q) leaves,
the dimension of the polynomial space. This argument only needs
an upper bound on dimension as functions over the finite field.

At a fixed leaf the tracked labels specify at most (q B)² shifts
that could pair two of them. Take a union bound over leaves and
average back over simulated orders, good partitions and tester
coins to obtain (1). For q ≤ c k with sufficiently small c > 0,
the binomial coefficient is at most 3^(k/2) by the bound
binom(u,v) ≤ (eu/v)^v. The polynomial factor in k is harmless.

This example separates adaptive tests **without** shared information
from tests chosen after a common preparation. Once the shift is
supplied, one comparison of a random pair suffices. In particular
a general positive proof using extrema tests has to account for
how the tester learns which sets to probe.

## Formal scope

[Lean](../../LinearMatroid/HiddenExtrema.lean) checks the triangular
counting step. Given the evaluations at witness shifts, recover the
ternary weights in any linear combination starting from the last
leaf. Encoding these combinations in D ternary coordinates forces
at most D leaves. The construction of the polynomial encoding,
the binary matroid and probability arguments are written proofs.
