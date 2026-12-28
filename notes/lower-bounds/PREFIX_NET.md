# Short win proofs can only be hidden by cuts of intermediate size

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

[One unrestricted set per win](GATE_TAIL.md) bypasses the grid example
when a suitable common set is available.

Take an arbitrary matroid on n labels, a transcript P of m comparisons,
and one fixed strict completion. Minimise. For a loser x let Y be
the labels cheaper than x. A **cut at x** is a subset C of Y
whose deletion makes x win. We count inclusion-minimal cuts.
Equivalently these are the cocircuits containing x in the restriction
to Y+x, with x removed. Indeed the complement in Y of a minimal
cut is maximal among sets not spanning x, hence a hyperplane of
this restriction. A cut is nonempty since x loses.

Here is a sufficient condition for recovering winners with short
proofs even if no loser has a short proof. The condition on losers
depends only on the matroid and true order. It is independent of
which comparisons we learned.

## Result

Put l = ceil(log₂(n+1)), b = ceil(log₂(l+1)), K = 16lb.
Fix a claim size d ≥ 1, integers a,t ≥ 1 and 0 < ε < 1.
Let B count losers x with t pairwise disjoint minimal cuts at x,
each of size

    a < |C| ≤ d K.

Let g count the actual winners with a certificate of at most d
further true comparisons given P. In expected
O_{d,a,t,ε}(n log₂(2+m/n)) comparisons on every input we can
return a set missing at most εn of these g winners and with at most

    B + εn   false positives in expectation.

The algorithm needs neither B nor any cut. In fact on the successful
sampling event the only false positives are among B and an exceptional
set of at most εn/2 losers. Apply the same statement in the dual with
the order reversed for short losses.

By [noisy partial answers](../certificates/NOISY.md), it suffices on every required
two-basis instance to obtain E[g − 96 B] ≥ δn with a linear expected
preparation, for fixed positive δ and fixed d,a,t. Take ε < δ/194.
This is a sufficient condition. The last section shows why the
exception B cannot simply be dropped from the counting proof.

## A common ordered sample for many hidden prefixes

On n keys give up to n arbitrary sets. Spend expected O(n)
comparisons to obtain a sorted subset S of expected size O(n/l)
that, with probability at least 1−n exp(−2l), meets the first
K keys of **every** set of size at least K.

1. Retain each key independently with probability 1/b in T.
2. Find the first 8l members of T in every set, or all if fewer.
   Use [ordered jumps](../batches/SPAN_BATCH.md#a-tool-for-small-budgets)
   on T, with cardinality on each set truncated at 8l.
   For u = |T| the conditional bound is
   O(u log₂(2+n(8l)²/u)), zero for u = 0. Concavity and E u = n/b
   give O((n/b) log₂(2+64bl²)) = O(n).
3. From T mark each key with probability b/l. For each returned
   list of length 8l missed entirely, add its first key. Sort the
   resulting S. In expectation at most n/l keys are marked and at
   most n exp(−8b) are added. Sorting costs expected O(n).

For each long set the number sampled among its first K has mean
16l. The lower-tail Chernoff bound gives failure probability at most
exp(−2l). Union bound over the sets. This is a Monte Carlo guarantee
for hitting, even though the reported order on S is exact. For the
main result take S to be everything for the finitely many n with
n exp(−2l) > ε/2.

The width is sharp up to constants for this general sampling task
with a fixed size cap Cn/l. To see this, take n independent random
sets of size w = floor(l ln l / (8(C+1))). For a fixed proposed
sample of size ≤ Cn/l, one random set misses it with probability
at least (1−2C/l)^w ≥ l^(−1/2) for sufficiently large n, by sampling
without replacement. So the probability of hitting all sets is at
most exp(−n/√l). There are exp(O_C(n ln(l)/l)) possible samples,
giving examples with no such hitting set even with the order known.
A constant success probability and expected size O(n/l) would also
imply existence with a larger constant cap by Markov.

## Spending the sample once

Take the n weak successor sets in P as the input sets. Keep the
comparisons used to sort S together with P. Reachability in this
transcript includes the entire order of S.

Use [redirection](REDIRECT.md) to list all sound feasible win
claims U of size ≤ d. A claim asks that all its endpoints z be
dearer than x. At an actual loser x write

    Cₓ(z) = {y in Y : z ≤ₚ y},      Rₓ(U) = union over z in U of Cₓ(z).

Every Rₓ(U) is a cut. The largest possible prefix under the claim
excludes the upsets of U, x and its forced successors. It includes
Y minus Rₓ(U), so diminishing returns gives the cut property.

If S meets Rₓ(U), the latest sampled key cheaper than x hits the
claim in the enriched transcript. This **same** key works for all
such claims at x, without finding x's place in the sample. For
every other claim each cone is shorter than K on sampling success,
since Y cuts a prefix from each successor set. Thus |Rₓ(U)| ≤ dK.

Suppose the remaining regions pack t+s disjoint members. Shrink
each to a minimal cut. They remain disjoint. Either x counts towards
B or at least s of the cuts have size at most a.

## Why small cuts are scarce in large disjoint families

This argument uses no transcript. Delete each label independently
with probability q = ε/8, in the analysis only. If a loser has s
disjoint cuts of size ≤ a, it survives and becomes a winner with
probability at least

    (1−q) [1−(1−q^a)^s].

The events of completely deleting these cuts are independent of each
other and of x surviving. Choose s = ceil(q^(−a)), making the
display greater than 1/2. Surviving winners stay winners and total
rank cannot increase. Hence the expected number of promotions is at
most qn and fewer than εn/2 losers have such a packing. This is the
[deletion charge](CONE_DELETION.md) applied to the cuts themselves.

For every other loser outside B, the [union packing theorem](CONE_PACKING.md#unions-of-d-cones)
supplies a fractional blocker costing at most 2d(t+s) for the
remaining claims. Apply that preparation to the **original** P,
keeping the sorted sample comparisons too. Add unit mass at the
common sample witness if needed. Normalise and use [fractional
search](FRACTIONAL_CLAIMS.md), discarding impossible claims and
handling newly fixed bits directly. All these applications are
simultaneous over families chosen using the hidden order. The
algorithm runs on the full original claim lists and never partitions
them by contact with S. Each eligible winner still has a satisfied
claim or has become fixed. Sampling failure adds at most εn/2 in
expected errors. Jensen's inequality pays for the random transcript
length in the subsequent search.

## A binary obstruction even with two supplied bases

Use the grid [u]^u with N = u^u points. There are N axis lines.
Let A be the binary incidence matrix with lines as rows and points
as columns. Supply the identity basis on 2N coordinates and the
second basis

    [ A  I ]
    [ I  0 ].

The lower coordinates determine the point coefficients, then the
upper coordinates determine the remaining coefficients, proving
invertibility. Place the identity first, the N point columns in
lexicographic order next, and the rest last.

For each point x and each direction j its line coordinate gives a
fundamental cocircuit in the prefix through x. Removing x leaves
the identity label for the line and all earlier points on it, a
minimal cut of size exactly xⱼ with digits numbered 1 through u.
Different directions give disjoint cuts. For every fixed a,t, a
fraction tending to one of the points have at least t digits above
a, and u < K for large u. Thus B can be linear. Even sizes between
u/2 and u suffice for this example. This is a limit of the
transcript-independent statistic. The optimum here is easy and
the argument does not require any particular claims to exist.

## Verification

[Lean](../../LinearMatroid/PrefixNet.lean) checks prefix transfer, the
union size bound, shrinking and simultaneous extraction of disjoint
minimal cuts. [ConeDeletion](../../LinearMatroid/ConeDeletion.lean)
checks the promotion charge. The sampling analysis, LP application,
size lower bound and examples are mathematical proofs.
[The test](../../scripts/check_prefix_net.py) simulates the ordered jump oracle
and checks hitting conditional on sufficient sampling, including a
scaled version exercising missed lists.
