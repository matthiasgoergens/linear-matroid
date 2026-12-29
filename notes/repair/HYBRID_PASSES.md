# One global pass and local passes for multiplicity

For n keys and total absolute count error k as in
[square-root repair](ROOT_REPAIR.md), put H = 1 + log* n. We can
recover all bases exactly on every order in expected

    O(n H log₂(2H+k/n) log₂(2+k/n))                           (1)

key comparisons. No error estimate is needed. Total rank or corank
can replace k. The same bound holds for integer submodular increments
with forecasts. Structural computation can be exponential.

The [previous second logarithm](../packets/PACKET_RATE.md) was
log₂(2H+k/n). Thus a batch of (log₂(2H))^c ordinary matroids on
the same keys now costs O_c(n H log₂(2H) log₂(2+log₂(2H))) for
fixed c ≥ 0. For polynomially many in H the older packet bound
already gives O(n H log₂²(2H)). For sparse errors retain
[the density bound](ROOT_REPAIR.md#stopping-at-the-error-density).

## Why two prices?

Take m groups with at most M occurrences each. Seek O(m) wrong bits
in total, enough for exact repair by (1) of ROOT_REPAIR. The
[global tree proof](../general/GROUP_FUTURE.md) gets O(m) bad groups
with one pass. Each could cost M bits. To pay just O(m/M) bad groups
increase the public penalty by M, **keeping the first probe budget
unchanged**. A few local passes shrink the first-pass exceptions
before we choose a public split. This offsets the larger penalty
even on a traversal that changes in response to those passes.

## Setup

Use H at 2m, c = ⌈log₂(16HM)⌉, D = 2^c. Use the legal split trees
of [GROUP_FUTURE §1](../general/GROUP_FUTURE.md#1-which-trees-count)
with [packet thresholds](../packets/PACKET_RATE.md#length-first).
At size u put l = ⌈log₂ u⌉, sort when l ≤ 16c and otherwise close
when the group component exceeds D l. The two-step size estimate
there gives depth O(H), total internal volume O(mH). Write s for
the number of hidden triggers at a node, T for their sum. Thus
s ≤ u/(Dl) and T = O(m/M).

As before let P(N) be the floor log of the number of public trees
on N, v(S) the sum of child prices of a split S and d(S) = P(N)−v(S).
Write P = P(root). The [tree and aggregate descriptions](../general/GROUP_FUTURE.md#2-two-descriptions-paid-once)
still cost O(cm) bits. Indeed the forest depths need O(c) bits each,
and ordered trigger headers cost O(u/D) per node with fixed padded
slots. So P = O(cm). There are at most 2m internal nodes, since unary
steps remove a trigger. Give equal initial shares to the public trees
and then their possible aggregate vectors. Keep only guesses compatible
with the public decisions without renormalising.

At entry to each nonleaf take the hidden split at the local true
optimum for analysis, then sample fresh anchors at rate 1/l and sort
them in expected O(u) comparisons. Use [the fixed anchor slots](../general/KEY_FLOOD.md#the-fixed-plan)
for every pass here. Mark permanently the triggers and closed keys
that have no separating anchor through their own trigger. Their
number t has conditional expectation at most (1+l)s ≤ 2u/D by
the geometric run ending at each fixed trigger. This estimate
conditions only on entry, since later splits depend on the sample.

## First pass on the global population

At each node branch by the hidden split fractions 2^(−1−d(S)).
The aggregate guess already supplies the node basis. Send anchor
dates for the ordered triggers with O(u/D) more bits. Use the two
[forecast tests](../general/KEY_FLOOD.md#describe-only-bad-keys)
for each key. They check that a closed key precedes its own date
and that the key is at or beyond the last date of an incoming
crossing. Missing tests are blank. Probe by weighted medians with
a+c comparisons per row for a = 32c. Give 2^a extra copies to each
unresolved forecast. Total mass grows by at most 1+1/D per row.

Write X for the sum of hidden drops d(S) on the visited nodes and
I for the sum of first-pass bad counts, including permanent marks.
Each nonpermanent bad key had an unresolved forecast. Comparing
the actual record with total mass as in GROUP_FUTURE yields

    a I ≤ P + X + E,                E = O(cm) + a ∑ t.        (2)

In particular E has expectation O(cm). The split overhead is one
bit per node and growth costs O(mH/D) bits. The only updates of
this population are these first passes and public pruning. Later
comparisons may affect the public choices without charging any
additional message. Every possible final public tree was guessed
at entry.

## Local passes before committing

At the same node do z = ⌈log₄ M⌉ further passes with fresh populations
using [replacement](../general/KEY_FLOOD.md#why-the-plan-survives).
Keep the previous public slot intervals. Good groups move to their
public lower slots in the hypothetical reference. Bad groups stay
in true order. The slack argument there keeps all prefixes saturated,
the same blocks connected and each trigger last locally. Therefore
the replacement basis still lifts from the same legal split, with
canonical trigger bits. Good endpoints continue to certify every
crossing between them.

For v bad groups send the bad mask, their new counts, the ordered
trigger and date header, and the sparse forest into bad heads.
The [local code and searches](../general/KEY_FLOOD.md#comparison-and-error-accounts)
cost at most 4cv + O(u/D) bits and O(uc) comparisons per pass.
With reward exponent 32c the next bad count is at most

    v/4 + t + O(u/D).

The header fits since s l ≤ u/D. No bad set has to be learned.
Summing the geometric recurrence and then the nodes, the final
bad total R satisfies

    M R ≤ I + W,            W = O(M ∑ t + M ∑ u/D).           (3)

Hence E[W] = O(m). This holds also for M = 1 with zero extra passes.

## Public choices and repair

Only now choose the public split U minimising v(U)+Ma e(U), where
e is the minimum group cover of uncertified crossings at a lifted
basis plus the trigger count. With i final bad groups the hidden
choice costs e(S) ≤ i+2s. Put F = ∑ e(U). Public drops telescope
exactly as in [the one-pass proof](../general/GROUP_FUTURE.md#4-pay-for-mistakes).
Thus by (2) and (3),

    X + Ma F ≤ P + Ma(R+2T),
        Ma F ≤ 2P + E + a W + 2Ma T.

So E F = O(m/M). Recursively lift the public answers. The improving
cut bound and forcing triggers charge at most 2MF wrong bits.
Apply [square-root repair](ROOT_REPAIR.md) with fresh coins, using
E √k ≤ √(E k). Its expected cost O(m H log₂(2H)) fits the total
O(m H c log₂(2M)) including all searches and terminal sorts.

For V occurrences on n keys split at M = ⌈V/n⌉, giving at most 2n
groups. This proves (1) with V in place of k. Use [the two transfers](../packets/PACKET_RATE.md#two-transfers-with-the-same-rate)
first to rank and then to forecast error. For explicit Jensen bounds
dominate the product of logs at x by

    log₂(2H) log₂(4+x) + log₂²(4+x).

This is within a constant factor, increasing and concave on x ≥ 0.
Its perspective is nondecreasing in both arguments. At thinning depth
j the logarithm of 4+x grows by at most j plus an absolute constant
in the upper bound, and key count falls by 2^j. Both geometric sums
converge at the claimed rate. The transfer needs no bound on copies.

[RootRepair.lean](../../LinearMatroid/RootRepair.lean) checks the
combination of (2), (3) and the public telescope in theorem
`hybrid`. The population, replacement and sampling arguments are
written proofs. The arbitrary-matroid linear question remains open.
