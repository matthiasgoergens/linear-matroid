# Sparse access to a tower of buckets on the paid prior

[Sublinear address entropy](SPARSE_ADDRESSES.md) reduces prediction to o(n) expected comparisons for the same tower range when preparation costs o(jn).

Suppose linear comparisons fail. Use the **one-sided**
[paid critical prior](../prediction/PAID_DENSITY.md) with fixed
d≥2 and game parameter j tending to infinity. Write A(a) for
the worst expected exact comparison rate per label through size a.
Let an ordered grid of B≤n buckets have unit comparison boundary
tests and preparation cost o(j³ n) in expectation. Assume

    a = max(1,ceil(log₂ B)),          A(a) = o(j³).

This allows a tower of twos of height j, for example, by the
[general upper bound](../general/FUTURE_TREES.md). The paid
obstruction applied to exact optimisation itself forces A(n)=Ω(j³).

**After preparation**, using the distribution as advice,

1. O(n) expected comparisons locate all but o(n) expected labels
   in their exact buckets, with the omissions identified.
2. Alternatively O(n) expected comparisons testing only o(n)
   expected target labels predict every address with o(n) expected
   errors. This version need not identify its mistakes.

For B equal-size buckets with B=n^o(1), the second result includes
preparation, with all comparisons involving just o(n) expected
distinct labels. For arbitrary prepared grids the target count
excludes the boundary labels used by the tests.

The first part transfers [direct gap search](DIRECT_GAPS.md) from
a two-sided local record to a one-sided paid game. The second uses
[whole-address decoding](GRID_PINS.md). It improves the earlier
range log B=o(j³), and caps cost at linear in the larger range.
The earlier method needs no distributional search and can still be
cheaper for smaller grids.

## 1. Little mass in small components

Restrict and contract to the true bucket slices. Call a label small
if its slice component has at most a labels. Write h for their
number and w for the number of winners among them.

**E w=o(n).** Use just the primal part of
[whole-cell closing](../general/CELL_CLOSING.md#2-find-a-public-family-of-disjoint-small-or-easy-problems)
with X the winners in small components, size limit a and b=j.
This is the analysis witness, never supplied to the algorithm.
The public search yields at least w−n/j winner reports with at
most n/j mistakes. Its expected ordinary cost is O(n(j+A(a)))
by solving the selected disjoint projections internally. These
are ordinary comparisons, with no paid exact calls. The paid
obstruction with fixed mistake penalty gives the claim. Having
few small winners alone would allow many small losers.

Use the [partial-address message](DIRECT_GAPS.md#1-two-uses-of-one-short-description)
that gives a blank at small labels and the exact address at all
others. It has O(n) bits. Indeed close live connected components
larger than a at bucket ends in the true fundamental graph. The
basis and spanning forest degrees recover the blocks. A fresh
mask and one date per large block locate every nonsmall component
since it closes on arrival. Send the small mask as well.

Run the [posterior address search](DIRECT_GAPS.md#2-concentrate-comparisons-on-the-unresolved-rows)
with a stricter stopping rule. Omit a label only if its conditional
blank probability is at least 1−1/j. Otherwise a heavy address
equality test succeeds with probability at least 1/(3j), or a
balanced threshold test gains at least h₂(1/3)/j bits about the
message, where h₂ is binary entropy. Thus the expected cost is
O(jn) by counting successful equalities and charging information
by the chain rule. Known addresses are verified. The expected
number of omitted nonsmall labels is at most n/j by conditioning
at the instant of omission.

Let D be the omissions, m=|D| and z the number of actual winners
in D. We have E z ≤ E w+n/j=o(n). Delete D. All surviving
original winners still win, so the restriction has rank at least
ρn−z and at most z extra winners, where ρ≥1/2 is the actual
uniform density. Its rank excess above density ρ is at least
ρm−z. The [auxiliary rank obstruction](GRID_PINS.md#growing-grids-on-the-paid-critical-prior)
applies to this restriction since the preparation including the
search costs o(j³ n). Consequently E m=o(n).

## 2. Deleting holes costs only once

Let F be the direct sum of all true slices. Let F' be the
corresponding direct sum after deleting D from the original input,
which is computable from the known addresses. Write r and r'
for these two rank functions and U for the surviving labels.
Write b=r(E)−r(U) and l=r(E)−r'(U), so 0≤l≤b≤m.

For every Y ⊆ U,

    0 ≤ r'(Y)−r(Y) ≤ b−l.

In each bucket the earlier contracted set shrank. The increase
on a test subset cannot exceed the increase on the whole remaining
bucket, by diminishing returns applied to the rest of the bucket.
Sum over buckets. Two consequences follow.

* The quantity H in [grid pins](GRID_PINS.md#the-two-quantities)
  equals max over Y of ρ|Y|−r(Y). Let Y attain it. Contracting
  Y−D in F' gives rank excess over density ρ of at least H−m.
  Indeed use r'(Y−D) ≤ r(Y)+b−l and |Y−D|≥|Y|−m.
  The algorithm maximises this excess on F' without knowing Y.
  All its winners win on the surviving input, so at most z of
  them fail globally. The auxiliary rank obstruction gives E H=o(n).
  In particular ρh ≤ H+w by taking all small components. Hence
  E h=o(n). Rerun the original search with stopping probability
  1/2 from the start. This costs O(n) expected comparisons and
  omits at most 2 E h labels in expectation, proving part 1.
* For any S ⊆ E the nullity of S in F* is at most the nullity
  of S ∩ U in (F')* plus m. Indeed their difference is
  l+r'(U−S)−r(E−S) ≤ b. Run the best discounted filter through
  any fixed denominator J on (F')*. The rejection reports are
  winners of the surviving input, with at most z errors. Thus
  the expected gain at price two is o(n), since the paid price
  is at most two. By the [reciprocal bound](PREFIX_PINS.md#what-pays-for-a-missed-label)
  and restricting a product sample to U, the expected nullity
  v_J in F* at rate 1/J satisfies

      E v_J ≤ (2/3)^(J−1)n + o(n).

  Here the sample for the inequality is drawn independently
  after the omission experiment. No control of changes to the
  number of coloops under deletion is needed.

## 3. Search only the pins

Draw rate-p pins independently after grid preparation. Apply the
1/2 search just to these targets. The same O(n)-bit message works,
and expected omissions among the pins are at most 2p E h=o(n).
Use only pins with verified addresses in the decoder. The early
bound is unchanged since it holds for every pin set.

For the late bound take k independent copies of this experiment
conditional on the input and grid. The common late set from
[the telescoping proof](GRID_PINS.md#late-labels) lies in the
union of the labels never sampled and all omitted pins. The latter
increase nullity by at most their total size, o(n) in expectation
at fixed k. With J=floor((1−p)^(−k))≥2 the first set's expected
nullity is at most E v_J. Thus for the overall mean late fraction μ,

    (ρ−t) μ^k ≤ (2/3)^(J−1) + (k−1)t + o(1).

The probability of being missed in every copy is the kth power
of the conditional probability. Apply convexity over labels and
inputs. First fix p and a target error, choose k large and then
tilt t small as in grid pins. E H=o(n) handles early labels.
A slow diagonal choice makes both p and the error tend to zero.
The comparison constant stays bounded since the search uses the
same message and stopping threshold for every p.

For equal-size buckets, take the [independent empirical grid](GRID_PINS.md#growing-grids-on-the-paid-critical-prior)
on ceil(√n) labels. Sorting these labels is o(n) comparisons and
the expected number of wrong addresses from boundary rounding is
O(B n^(3/4))=o(n) when B=n^o(1). All searches compare pins to these
sample pivots. Tower height j satisfies this size condition since
A(n)=Ω(j³) and A(n)=O((1+log* n) log(2+log* n)).

This does not give an equally cheap way to find the mistakes in
part 2, or to solve the remaining within-bucket optimisation problems.

[Lean](../../LinearMatroid/GridOmission.lean) checks the rank-growth
inequality and transfer arithmetic. The search, probability and
critical-prior deductions are written proofs.
