# How much must we learn before choosing the scans?

[Adaptive scans and rank partitions](../lower-bounds/SCAN_ROUNDS.md) can require Ω(n log⁽ᴿ⁾ n) charge in R rounds, even when one extra round of ordinary comparisons suffices at linear cost on the promise.

[Change scans](CHANGE_SCAN.md) can recover the differences along a
sequence of matroids. Could we choose a sequence from the unweighted
matroid alone and add the component bounds to get linear comparisons?

**No.** Even a random collection of scans with arbitrary decoding
needs Ω(n log n) total **scan charge** on some binary matroids.
This holds already for predicting a rank-sized set missing at most
n/96 winners in expectation. A preliminary o(n) comparisons cannot
give a uniform linear charge either.

This is a lower bound on a proposed proof of linearity. It is not a
lower bound on actual comparisons. The promised hard inputs are easy
in two batches. Comparisons made inside one scan might be particularly
useful for choosing the next one.

## Model and quantitative result

A report on C returns one value per x in C, an arbitrary public
function of x and the set of earlier labels in C. It may have its
own partial order on C guaranteed true on the inputs assigned to
this plan. Let a be the maximum number of disjoint adjacent pairs
in **one** legal local order whose individual legal swaps change
the report. Charge

    |C| q(a),    q(0) = 0,   q(a) = 1 + floor(log₂ a) for a ≥ 1.

This is within a constant factor of the component bound of
[the scan theorem](CHANGE_SCAN.md#the-comparison-bound). Its
locality argument puts each component of a greedy difference in
this model. Reversal for dual calls just complements predecessor
sets among the other labels. A report with a = 0 is constant by
connectivity of linear extensions.

Before choosing reports receive a message A depending on the input
and independent coins W. Given A,W choose **all** reports and
decode from A,W and their outputs. Charge the sum Q, counting
overlaps. Inside the reports one may share comparisons or use any
algorithm. The decoder cannot use those internal transcripts.
An adaptive comparison prefix is allowed as A. Its conditional
mutual information I with the input given W, in bits, is at most
its expected length by prefix coding.

Take b independent [translation switches](../adaptive-tests/SHIFT_PAIRS.md)
of size 12r each, r a power of three. The binary matroid is the
direct sum, supplied as two disjoint bases. Put n = 12br and
L = log₂ r. For expected misses at most n/96 on this distribution,

    I + 4 E Q / r ≥ (7/8) b L − O(b).                         (1)

In fact we can disclose all shifts to the decoder **after** report
selection. With no message, take b = 1. For the o(n) prefix claim,
one can fix r arbitrarily large and let b grow. Then I/b tends to
zero and the required charge per label grows with log r. Isolated
loops can pad sizes if needed, or just use the stated subsequences.

The coefficient 7/8 on the information threshold is sharp. On these
orders a linear charge is possible with I = (7/8)bL. For exact
answers replace 7/8 by 1 on both sides of this threshold statement.

## What a fixed report can see

In copy j the uniform shift Dⱼ matches 2r disjoint target pairs.
Each pair is consecutive, in independent fair orientation, and
greedy takes its first label. The pair blocks have fixed order
given the shift. Distinct shifts use disjoint **addresses**, meaning
unordered pairs of labels. Concatenate copies. See the
[binary construction](../adaptive-tests/SHIFT_PAIRS.md#a-hidden-translation)
for the selector labels implementing the shifts by contraction.

Fix a plan and the shifts. A pair is hit by a report if both ends
belong to it, are incomparable in its partial order and swapping
them changes its output. For comparable pairs the plan itself
already prescribes the orientation. That information will be
charged to A. For an incomparable pair the hit test uses just the
predecessor **set** of the pair, so it is independent of all pair
orientations. It also ignores other shifts, since all other copies
are wholly earlier or wholly later. A report omitting either end
cannot see the flip.

For precision, on shifts with no feasible orientation for this plan
in a given copy, score zero there. One can check feasibility locally
by projecting all report constraints to the copy. Cross-copy
constraints are automatic for any plan that occurs. Within a copy
the constraints either fail, prescribe particular bits, or hold
regardless of the bits. Hence every feasible shift can be combined
with fixed feasible choices in the other copies for testing the
report orders, even if the message rule would select another plan.

For one report let s count its target labels in this copy. Across
**any k distinct shifts** its total hits T satisfy

    T ≤ s²,     T ≤ k a,     T ≤ k s.

The first counts distinct addresses. The second uses simultaneous
sensitivity on the projected order, since the disjoint pairs are
still adjacent. The third just counts endpoints.

Put d = floor((log₂ k)/2). Then

    d T ≤ 2 k s q(a).                                         (2)

Ignore zero charges. If d ≤ q use T ≤ ks. Otherwise d² ≤ 2·2^d
and a ≤ 2^q give d²a ≤ 2k. If ds ≤ k use T ≤ s². If ds > k use
T ≤ ka and da ≤ 2k/d < 2s.

Let Qⱼ sum s q(a) over reports, so Σ Qⱼ ≤ Q even when a report
spans many copies. Rank all r shifts for copy j by decreasing
number of distinct pairs hit by the plan, breaking ties publicly.
For the kth shift write h for its hit fraction among the 2r pairs.
Sum (2) over reports on the first k shifts. Their union counts at
least k·2rh pairs, whence

    d h ≤ Qⱼ/r.                                               (3)

This bound on **every** rank is why advice can be charged at the
scale of the full shift entropy.

## Paying for shifts and orientations separately

Given A,W encode Dⱼ by tossing a coin of probability h for the
actual shift. Send a flag, then on success send the rank k in
Elias gamma code of length 2 floor(log₂ k)+1 ≤ 4d+3. Otherwise
send the literal shift in ceil L bits. Either branch decodes, so
the conditional entropy is bounded by the mean length (one could
also choose the shorter encoding). By (3) it is at most

    4 + E[(1−h)L + 4Qⱼ/r].

Let U be the total number of unhit pairs. Subadditivity and the
independent uniform initial shifts give

    bL − I ≤ H(D | A,W) ≤ 4b + L E U/(2r) + 4 E Q/r.          (4)

A might also encode orientations or correlations between them.
Use the [hidden signs calculation](../adaptive-tests/SHIFT_ADVICE.md).
Given A,W,D expose the hit bits and then the unhit bits. The
decoder can already make its prediction before the unhit bits
are exposed. Indeed orientations prescribed by the plan are known,
and all other unhit bits can be varied freely without changing any
report. The comparison constraints still hold under these flips.
The message rule need not select the same plan on the modified
input. We are evaluating the **fixed** reports.

In this exposure order the sum of expected conditional bit entropy
deficits from one is at most I, by the chain rule. The true signs
were uniform independent given D,W, and the permutation of bits
is fixed given A,W,D. At a bit of conditional probability p, any
guess of the two memberships has expected Hamming loss at least
1−|2p−1|. Pinsker gives squared bias at most twice the bit deficit.
Cauchy–Schwarz over 2br positions therefore gives

    E U ≤ 2 E misses + 2√(br I) ≤ br/4 + 2√(br I).

Substitute into (4). We may assume I ≤ bL, since otherwise (1)
already holds. The bias term costs at most bL√(L/r) = O(b).
This proves (1), also for random plans with variable charge.

## Matching the information threshold on the promise

Independently activate each copy with probability 7/8 using W.
Supply its shift in A exactly when active. Thus I = (7/8)bL.
Compare all matched pairs in active copies by two-label reports
and guess all left targets in inactive ones. With the shifts we
also know every nontarget membership. If shifts are not supplied
after selection, include O(log r) fixed two-label reports per copy
testing selectors against a target as in the switch construction.
The expected number of misses is exactly br/8 = n/96 on the
distribution. To obtain the same guarantee on each promised order
guess the left or right bank by a fair coin. Activate everything
for exact recovery.

There is also an interpolation using genuine minors. Reveal the
first t ternary coordinates of each shift, leaving u = r/3^t
possibilities. For every left prefix p use the u left positions
with that prefix and the u right positions with prefix p plus
the revealed shift prefix. Keep both binary multipliers. Contract
all outside targets and all mates. Keep only the selectors whose
frequency starts with t zeros, deleting all others. This gives
a report on 10u labels, greedy versus all loops.

Indeed the contraction projects to the two chosen coordinate
blocks. Retained characters ignore the fixed prefixes. The early
selectors are exactly the slopes for the suffix shift, so the
same Fourier argument makes the remaining target pairs parallel
independent pairs. The report gives all target memberships in
these blocks. The repeated selectors are charged separately.
With the fixed selector tests above, total charge is O(n(1+log u))
for exact answers, matching (4) up to constants and additive linear
cost for I = b log₂(r/u). No promise-free upper bound is claimed.

## Verification

[Lean](../../LinearMatroid/ScanAdvice.lean) checks the arithmetic
of the three hit bounds implying (2), summation at a ranked shift,
and the normalised tradeoff given the entropy and bias inequalities.
The information argument and matroid constructions are written
proofs. [Small tests](../../scripts/check_scan_advice.py) check
the projected binary minors at every revealed prefix through
dimension three.
