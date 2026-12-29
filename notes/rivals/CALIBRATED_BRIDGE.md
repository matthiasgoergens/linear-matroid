# Certain synthetic partners can hide an arbitrary optimum

The [partial group theorem](PARTIAL_LEAKAGE.md) uses unshifted random
priorities. What if we [calibrate](CALIBRATED.md) by adding offsets
to reproduce the actual probability of winning at every label?

**Even an isolated pair with partner probability one can hide a
completely unpredictable bit.** This can happen on linearly many
disjoint pairs, with every marginal exactly one half. In fact
optimising on just one designated label per such pair is equivalent
to the general linear-comparison problem.

Here is the precise distributional task. The algorithm knows the
matroid, the prior on real orders and a list of disjoint pairs
(xᵢ,yᵢ). Every real winner marginal is 1/2. Under calibrated independent
uniform priorities each pair has q(xᵢ,yᵢ) = 1. This means that in
the scan omitting one partner, the other is always the label first
spanning it, almost surely. The desired output is just the real
membership bits of the xᵢ. We may even supply for free the results
of **all comparisons except those between two designated x labels**.

A zero-error solver on the support of every such prior with mean
O(N) comparisons on N labels gives an exact Las Vegas expected O(n)
solver for every matroid on n labels. The reverse implication is
immediate. In the reduction the free comparisons together give
**zero information** about the entire desired answer. Constants
in this existence proof are large. The result concerns an initial
calibration. Recalibration after observing the free comparisons
can expose the original problem.

## Start with a parent whose marginals are half

Take any matroid P on b labels with a prior under which each
label wins with probability 1/2. Denote its answer by G. We first
embed this problem. The last section explains why it suffices.

Give each parent label i its own list of m bins Wᵢ, m = 2^40 + 2.
There are two labels per bin except bin m−1, which has one.
Use m numbered slots per list. Bin j can use slots 1 through
min(j+1,m). Slot 1 is special. **The set of lists using slot 1
must be independent in P.** This couples the lists. We will add
the designated pairs later.

For any local set let q and l be its matching ranks with slot 1
disabled and enabled. Globally the rank is

    Σᵢ qᵢ + r_P({i : lᵢ > qᵢ}).                               (1)

Indeed the extra slot adds at most one, and the largest feasible
collection of gains is a parent basis of the displayed set. This
is a matroid by [one-slot substitution](../structure/PORTS.md).
For the quotient property, add a dummy label adjacent only to slot
1. Deleting it gives l, contracting it gives q. Equivalently the
dummy is spanned precisely when l > q, a monotone condition.
The same argument applies after adding the private slots below.

On the full lists q = m−1 and l = m. A global basis therefore
takes m−1+aᵢ labels per list, where the bits a form a parent basis.
Half marginals are feasible. Draw a parent basis with those
marginals, take one uniform label per double bin and take the
singleton exactly on the lists with aᵢ = 1. These fit by using
slots 2 through m when aᵢ = 0 and slots 1 through m otherwise.

## Calibration must separate the first and last bins

Use calibrated scores U + c with independent uniform U on [0,1].
Here c is the negative of the discount in the calibration note.
We can choose c nondecreasing within each list, constant per bin.
Indeed take the least Euclidean norm maximiser of

    E min_basis B (U+c)(B) − Σ cᵢ/2.

A maximiser exists by calibration, and the maximiser set is closed
and convex. If an earlier label has higher c than a later one,
equalise the two while holding their sum fixed. Until they meet
the earlier inclusion probability is at most the later one. At
equal offsets this follows by interchanging the two uniforms. A
basis using just the earlier label can always replace it by the
later one, by nested eligibility. Thus conditional on all other
scores the best residual cost for taking just the later label
is no larger. Increasing the earlier cost and decreasing the later
one only strengthens the probability inequality. Consequently the
directional derivative during equalisation is nonnegative. This
contradicts least norm. The same argument works both ways in a bin.

**Claim.** On every list the last c exceeds the first by more than
two. We give the argument since a bounded range would invalidate
the construction.

Fix one list. Compare its synthetic winners B against the independent
coin sample S = {U < 1/2} on that list (S need not be matroid
independent). Define its raw loss as

    loss(B) = Σ_{x in B △ S} |Uₓ − 1/2|.

Put L = m−2. In the first L bins let Dⱼ be j+1 minus the number
of winners through bin j, including D₀ = 1. Then Dⱼ ≥ 0 by capacity
and E Dⱼ = 1 by calibration. In any block of 32 consecutive double
bins the number of winners is at most 32 plus the incoming D. The
number Z of coins in S there is binomial (64,1/2), with

    E (Z−32)₊ = 16 binom(64,32) / 2^64 > 3/2.

Thus at least 1/2 coin in expectation is missed, without assuming
independence from D. Only 1/4 coin in expectation lies within 1/256
below the cutoff. Each block costs at least 1/1024 in expected loss.
Using disjoint blocks gives E loss(B) ≥ L/32768.

For comparison, repair S on the first L bins to exactly L choices
under ordinary prefix quotas j. The number removed is the maximum
positive prefix surplus, by discarding one at each overflow.
The retained set extends to a basis of the quota matroid. The
centred prefix counts are a martingale with terminal variance L/2.
By the L² maximal inequality the expected number removed is at
most 2√(L/2). The expected number added is the same by the mean
sample size. Finish by taking one last-bin label and taking the
singleton iff aᵢ = 1. This replacement F differs from S in at most
4√L+3 labels in expectation. It is feasible with the very same
parent basis, by the nested slots.

If the offset range on this list were at most two, translate its
offsets into [0,2] when comparing these equal-size choices. Synthetic
optimality gives

    loss(B) ≤ loss(F) + c(F) − c(B).

The expected offset term equals E[c(F)−c(S)] since both B and S
have half marginals. Hence E loss(B) ≤ 3(4√L+3), strictly smaller
than L/32768. This proves the claim. The argument works on each
list separately even when parent choices are correlated.

## Insert the pairs into the price gaps

Give each list a new private slot 0. Add xᵢ,yᵢ eligible for slots
0 and 1 only. Also let both labels in the final bin use slot 0.
Everything else stays as before. Give the pair equal synthetic
offsets so its unit interval lies strictly between the first and
last bin intervals. This is possible by the claim.

Along every synthetic scan the old rank on a prefix of old labels
increases by exactly the number of pairs touched. To see this, in
a list before its pair arrives there is no final-bin label, so the
new slot is useless. Once either partner arrives, both first-bin
labels are already present. They span slot 1 even with it enabled,
since together they fill slots 1 and 2. Adding labels eligible only
for slot 1 could not increase rank. The private slot can add just
one and we attain it by placing a partner there. This argument works
with slot 1 both on and off, preserving the difference in (1).

Thus the synthetic winners are the old ones plus the earlier member
of each pair. All marginals are half, so these offsets are calibrated.
The same prefix calculation with either partner omitted shows its
threshold is the other partner. The [uniqueness of the calibrated
response](CALIBRATED.md#calibrate-even-on-a-proper-face) makes the
conclusion independent of the choice of maximising offsets.

## The real scan sends x to the parent

Split each old list into H and J. H takes one fixed label from
each of bins 1 through m−1. J takes the rest, including both
final-bin labels. Toss one fair coin independent of the parent
order. Scan the following batches from left to right. Only X,
the batch of all xᵢ, has unknown internal order, namely the parent
order. Y contains all yᵢ. All other orders are public.

    heads      Y   X   H   J
    tails      J   X   Y   H

On heads each y takes a private slot. On tails J alone has rank m
even with slot 1 disabled. Place the m−2 early labels in slots 2
through m−1 and the last two in slots m and 0. In either case
the local ranks agree before x arrives and **only the enabled
rank increases** at x. Thus (1) makes the X decisions exactly the
parent greedy decisions on either branch.

On heads all H labels now win, using slots 2 through m. The two
local ranks with the pair and H are m and m+1. On tails these same
ranks were already reached by J and x. Nothing further wins.
Consequently Y and H win exactly on heads, J exactly on tails,
and X according to G. Every marginal is half. Every supplied
comparison is a function of the coin alone and public information.
In particular comparing every pair reveals no information about G.

## From arbitrary matroids

Use the [two-base reduction](../projections/PARTIAL_STEP.md) and
take any prior on the resulting 2r-label problem. As in the
[uniform window construction](UNIFORM_WINDOW.md#padding-and-the-rank-window),
pad by 4r cheap and 4r expensive labels. The padded matroid has rank
5r and any 5r-set containing at least r expensive labels is a basis.
On this hard branch the old answer reads out unchanged.

Let h be the hard branch marginals. Use that branch with probability
1/4. On the other branch put a random basis first with marginals
(2−h)/3. These sum to 5r and every coordinate lies in [1/3,2/3].
The expensive-label sum is at least 4r/3, so [two-coordinate
rounding](UNIFORM_WINDOW.md#match-the-marginals-exactly) preserving
its floor suffices. This gives parent marginals exactly 1/2.

The embedding has constant size factor. A solver of linear mean cost
therefore costs linear in expectation conditional on the hard branch
as well. Simulate its comparisons on the original order. To ensure
correctness off support one can start with any full-support prior,
or mix any prior equally with the uniform law first. Finite minimax
on comparison trees then gives the worst-input expected bound.
This establishes the equivalence without any claim of a superlinear
lower bound. The construction is designed to expose a problem with
the initial partner statistic, and gives away its branch cheaply.

## Checks

[Lean](../../LinearMatroid/CalibratedBridge.lean) verifies local
rank identities given the matching counts, the binomial deviation
by Pascal recursion and the numerical loss contradiction.
[Exact small checks](../../scripts/check_calibrated_bridge.py)
use a matching oracle to test the local formulas through eight bins
and the two real scans on binary parents. They do not simulate the
large calibrated instance. The calibration, expectation arguments
and distributional reduction are written proofs.

[Resampling one price](PRICE_SWITCH.md) analyses joint changes under Gaussian prices calibrated to the whole answer law.
