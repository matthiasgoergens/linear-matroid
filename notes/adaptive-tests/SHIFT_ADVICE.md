# How much preparation before choosing the comparison rules?

[Choosing scans in advance](../general/SCAN_ADVICE.md) can cost Ω(n log n) in the component bound. On binary translation switches the information threshold for linear charge is sharp.

The [translation switch](SHIFT_PAIRS.md) is easy on the paired
orders if we first identify its shift. Can a sublinear number of
comparisons always tell us which tests to run? **No**, even when the
tests may then be computed by a fully adaptive comparison algorithm.

Take b copies of a switch with r = 3^d and concatenate their orders.
This is one binary matroid on n = 12br elements given as two bases.
The task is to predict a rank-sized set with at most n/96 expected
misses on every order. Allow independent coins W and a preliminary
message A, which may depend on both the coins and the entire input.
Charge information in bits. It suffices below that

    I(input data ; A | W) ≤ 2⁻⁵⁰ b                              (1)

under the indicated experiment. An arbitrary a-bit hint or an
adaptive prefix of expected length a on every order satisfies this
when a ≤ 2⁻⁵⁰ b. Given the coins, the stopped comparison replies
are prefix-free. The decoder gets A for free.

* **Global rules.** After A choose any closure on directed comparisons,
  even mixing different copies. As in [shift height](SHIFT_HEIGHT.md),
  require the expected worst loss over its spanning certificates
  to obey the prediction guarantee. On some input the expected
  row-block height is at least nd/192. The cost parameter
  n log₂(2+height/n) has expectation Ω(n log(2+d)) on the same input.
  These are parameter bounds only.
* **Local rules and ordered reports.** After A choose any family of
  directed-star closures and/or any family of [ordered prefix and
  extremum reports](EXTREMA_SHADOW.md). Compute the reports exactly
  and produce a simultaneous spanning certificate for the closures,
  or the joint closure itself. Decode from these outputs, A and W
  alone, with the same arbitrary-certificate guarantee. Some input
  requires Ω(n log r) expected **additional comparisons** as r grows.
  Internal comparisons can be fully adaptive and shared.

For instance with b = ⌈2⁵⁰(a+1)⌉, the second bound is
Ω(n log(n/(a+1))) as n/(a+1) tends to infinity. For any uniformly
sublinear preparation budget one can choose d tending to infinity
slowly and b large enough to meet (1). Thus such preparation cannot
give a linear worst-input bound by the proposed local method.
The numerical constants are deliberately loose.

## Two information accounts using the same message

In either experiment the complete random data Yᵢ of the copies are
initially independent. A copy is paired with probability 1/2 and
otherwise is a reference copy. In a paired copy the early auxiliary
labels select a matching of m = 2r target pairs. Orient each adjacent
pair by its own fair bit. Changing one bit changes just that comparison
and exchanges the two memberships. The two proofs use different
laws for the matching, block order and reference copies.

Let δ = 2⁻²⁴. We use (1) twice, each time with the full budget.

**Fresh copy.** Given W,A and the data of earlier copies, replace
just the current copy by an independent draw from its original law.
For any scores in [0,1] depending only on these variables and the
current copy, the sum of the absolute changes of expectation over
copies is at most δb. Indeed by independence the sum of the expected
conditional KL divergences from the original laws is I(Y;A|W).
Pinsker and Cauchy–Schwarz give at most √(b I(Y;A|W)) in total
variation summed over copies. Public auxiliary randomness independent
of all the data and advice can be included in W. Each replacement
is a separate calculation with the actual earlier history.

**Hidden signs.** Given W,A reveal all data except the paired sign
bits. Inspect any of the latter adaptively, then predict the
remaining h signs from what has been revealed. Here predictions
may select either, neither or both endpoints. If L is the total
membership Hamming loss, then

    E h ≤ E L + δbm ≤ (1/8 + δ) bm.                            (2)

To see this, expose all remaining bits after predicting, using a
public order. At each bit with conditional probability p of one,
the saving over one expected wrong membership bit is at most
|2p−1|. This includes predictions of both or neither. The sum of
expected squared biases over the entire adaptive reading is at most
2 I(Y;A|W). Conditional on the nonsign data the original sign law
is a fair product. After fixing W,A and these data, the adaptive
reading permutes the sign words bijectively and preserves the fair
reference law. Apply the KL chain rule and Pinsker to each bit.
Cauchy–Schwarz over at most bm bits gives the claimed allowance.
Finally L equals twice the number of misses and n = 6bm.

The second calculation is needed even if every copy separately
looks perfectly unbiased given the message. Advice can encode
parities between copies. Conditioning on all the other copies
before applying a per-copy information bound would be invalid.

## A closure across all copies

Use the [coordinate matching experiment](SHIFT_HEIGHT.md#a-matching-in-every-coordinate).
In a reference copy, order targets lexicographically with independent
fair reversals of the d ternary digits. Mark the directed cells of
the d unit-shift matchings. Each matching's directions depend only
on its own digit. In a paired copy, choose one of these d matchings
uniformly. Order its adjacent blocks by the projection dropping
that digit and using independent reversals of the others. This keeps
all the other marked directions unchanged.

For a paired copy i give the scan as base

* the marked cells of **earlier reference copies only**, and
* the other d−1 matching directions within copy i.

Use independent uniform target priorities in each copy. Scan matching
pairs by the smaller priority of their endpoints. Inspect the sign if
at least one direction lies outside the closure of the base and the
previously kept cells. Keep it if its actual direction escapes.
When both directions are redundant, leave the sign hidden.

This implements the hidden-sign experiment. Give the decoder the
certificate of all true comparisons except the hidden signs in
every paired copy. All its cells are known. Each skipped direction
is spanned by cells actually included, since no paired sign from
another copy was granted. The certificate works simultaneously
for all completions at fixed rules. A hypothetical flip can change
which message would be sent. Inequality (2) already accounts for
using the real message.

Let Q count inspected signs. Then E Q ≥ (3/8−δ)bm. Its summands
divided by m meet the fresh-copy condition, including when the
closure refers to all copies. Thus in the separate fresh calculations
the total expected inspections are at least (3/8−2δ)bm. Each
inspection now has conditional probability at least 1/2 of being
kept. Write G for the summed fresh expected keeps, counting zero
on reference copies. Hence G ≥ (3/16−δ)bm.

### Transferring the gains back

On each reference copy run the same scan for **each** coordinate
using independent artificial signs. Use the same preceding reference
base as above and the actual other coordinates in this copy. Retain
a kept cell when its sign agrees with the reference and its first
endpoint has smaller priority. The scan uses priorities only to order
the pairs. In the fresh calculation, agreement has probability 1/2
by the independent digit, and exchanging the two priorities preserves
the scan and gives another factor 1/2. These auxiliary priorities
are drawn independently of the chosen rules.

The summed fresh expected retained length is exactly dG/4. The two
copy types are equally likely, and a paired scan used a uniform
coordinate. Apply the fresh-copy estimate backwards to retained
lengths divided by dm. On the actual inputs we therefore have

    E length ≥ dG/4 − δbdm ≥ bdm/32 = nd/192.

Within each reference copy interleave by first-endpoint priority
and then decreasing second-endpoint weight, as in the
[one-copy proof](SHIFT_HEIGHT.md#put-all-the-charges-into-a-single-legal-sequence).
Concatenate in copy order. Earlier retained cells were included
in the next scan base and no endpoint occurs in two copies.
The sequence is legal even for a closure coupling all copies.
Its length is at most bdm. Averaging gives a fixed input with the
claimed expectation and a constant probability of length Ω(bdm).

## Local rules and ordered reports

Use the [local experiment](SHIFT_HEIGHT.md#a-quadratic-bound-for-local-closures)
on each paired copy. Select any of the r shifts uniformly. Assign
its blocks independently to early, middle and late with probabilities
1/4, 1/2 and 1/4, breaking ties publicly. Call a sign exposed if

* one direction escapes a local closure given all comparisons
  common to both orientations, or
* flipping the sign changes an ordered report or a function of
  an extremum.

Exposure depends only on the chosen plan and this copy's unsigned
data. A local centre sees fixed comparisons outside its copy.
For an ordered prefix the numbers of requested labels in earlier
copies are fixed, and inside the copy only the number preceding
the block matters. For a function of an extremum, make sure the
two possible extremal identities have different function values.
No paired signs are needed to decide exposure.

Inspect all exposed signs. Discarding every other sign simultaneously
gives a valid local certificate since at most one discarded sign
touches each centre. Unexposed flips preserve all reports, also
when performed in sequence. Thus (2) applies to this combined
decoder. The fresh expected number of middle exposed pairs is at
least (1/4−1/8−2δ)bm ≥ bm/16, counting zero on reference copies.

### A dense graph in the other half of the experiment

A reference copy retains each target independently with probability
1/8 in T. Place T first or last fairly within this copy, order it
uniformly and use fixed order on the rest. Before ordering T,
make a graph of readable addresses on T as follows.

* For a local rule use the [star test](SHIFT_HEIGHT.md#even-computing-a-certificate-costs-sorting-in-the-local-model),
  keeping fixed off-copy comparisons in the base. Place T last
  for a first-endpoint rule and first for a second-endpoint rule.
* For a prefix in a given direction put T first in that direction.
  Require both endpoints in the request and fewer than the quota
  other requested labels preceding them in the worst order of T,
  counting all earlier copies in that direction. For a function
  of one extremum use quota one and require distinct function
  values. This is the [ordered exposure test](EXTREMA_SHADOW.md#a-different-input-exposes-many-comparisons-simultaneously).

An edge qualifies if any witness works. Its orientation is readable
from the exact output for every order of T. The graph uses only
the plan, T, the placement coin and fixed copy boundaries.

For clarity there are just **two choices of placement**. At each
address take the placement accounting for at least half the middle
exposure probability. Conditional on the address being middle,
couple T so every other block touched by T is on the corresponding
outer side. For T first this is the early side, for T last the
late side. The chance of a hit is 15/64 ≤ 1/4. Thus all potential
local blockers within T were present on the paired input, and
all potential prefix blockers were counted there too. The coupling
works simultaneously for the witnesses of that placement. Keep
the distinguished endpoints with independent probability 1/8 each.
Losing factors 2 for the chosen placement, 2 for the fair placement
coin and 64 for endpoint retention costs at most 256. Summing over the r shifts converts fresh paired exposure
to fresh graph size. Counting zero on paired copies, the summed
fresh expected edge count is at least

    r (bm/16) / 256 = br²/2048.

Returning to the actual copies loses at most 2δbr² since there
are at most 2r² addresses per copy. Hence the actual expected
edge count is at least br²/4096.

### Paying for the orientations even after advice

Give the comparison decoder all data Z except the internal uniform
permutations of the reference sets T, leaving W and A as separate conditioning
variables. Let Dᵢ be the readable edge
directions in copy i, empty in paired copies. Any exact output
recovers them given W,A,Z. The comparison transcript is prefix-free
given W,A. Its expected length is therefore at least

    H(D | W,A,Z) ≥ Σᵢ H(Dᵢ | W,A,Z, earlier permutations).

For each conditional summand the graph is fixed. Under a fresh
uniform permutation the [gap entropy bound](EXTREMA_SHADOW.md#entropy-of-a-dense-bipartite-comparison-graph)
gives at least (edge count) log₂(1+r)/(2r) bits. Under the actual
law the total loss from this replacement is at most

    b + δb log₂((4r)!) ≤ b + 8δbr log₂(1+r).

Indeed the conditional permutations before advice are independent
uniform given Z, so their summed conditional divergences are
I(permutations ; A | W,Z) ≤ I(Y;A | W). The same Pinsker estimate
applies. At total variation t couple the two permutations to agree
except with probability t. One bit for disagreement and at most
log₂((4r)!) bits on that event bound the entropy difference.
The surviving lower bound is Ω(br log r) as claimed.

## Checks

[Lean](../../LinearMatroid/ShiftAdvice.lean) checks replay and coverage
under simultaneous hidden flips, the biased two-label loss,
a weighted squared-bias inequality and the final normalised count
bounds. The information inequalities, translation construction
and reduction to comparison transcripts are written proofs.

Run `python3 scripts/check_shift_advice.py` for random implications across
copies with parity advice. The tests vary hidden signs even when
this would change the message and verify replay for the fixed plan.
