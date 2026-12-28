# Provisional contractions for matroid certificates

The [Khanna–Putterman–Song paper](https://arxiv.org/pdf/2611.31187)
(KPS, §§1.2, 3 and 4) proves a deterministic linear comparison bound
for minimum spanning forests. It invokes the
[Pettie–Ramachandran reduction](https://web.eecs.umich.edu/~pettie/papers/jacm-optmsf.pdf)
for linear time. This is a new comparison algorithm. It does not prove
that Chazelle's original MST implementation runs in linear time.

## Two kinds of contraction

A Borůvka contraction commits a certified winner. KPS also use temporary
projections onto portals. The edges used in such a projection need
not be in the final forest. What matters is whether the projected
evidence can be lifted to the original graph using sufficiently light
edges. KPS explicitly account for projections that fail this test.
We give a sufficient test in arbitrary matroids below. It models a
single fixed projection, leaving the choice and scheduling of projections
open.

For a strict minimum problem, say a set F supports x if x belongs to
the closure of the members of F of weight at most w(x). For x outside
F this certifies rejection. Write U for the unsupported labels. Then
F union U contains the optimum. We need neither an optimum on F nor
an optimality certificate for the members of F. The quantity in KPS
Lemma 1.2 is

    |F| + |U| + sum of the input sizes of internal exact solves.

For m edges and v nonisolated vertices they bound it by
εm + C_ε sqrt(vm), with linear additional comparisons at fixed ε.
A constant number of Borůvka phases makes v small relative to the
original m. This accounting is related to our [two-child bound](../heaps/UPPER.md).
In the randomised matroid setting, sampling with probability p and
filtering already bounds the analogous expected sum by pn + r/p,
where n is size and r is rank. The missing step for general matroids
remains progress at balanced rank.

## A rank test for lifting a projection

Let C be provisionally contracted. Choose a reference set P satisfying

    r(P ∪ C) = r(P) + r(C).

It may be convenient to use virtual reference elements in an extension
of M, provided the original matroid is its restriction. No weight on
P is used as a reference. For a label x outside C write L for the
members of C strictly cheaper than x. Call x valid if

    x ∈ cl(P ∪ L).

Consider any collection V of valid labels outside C. **Every rejection
by greedy on (M/C)|V is a global rejection.** We can therefore delete
these labels while leaving the membership of C entirely open.

Proof. For x in V take Y to be its cheaper predecessors in V. Put
A = L ∪ Y and H = cl(P ∪ L). Validity at the earlier thresholds gives
Y ⊆ H and validity of x gives x ∈ H. The rank gain of adding C to H is

    r(H ∪ C) − r(H) = r(C) − r(L),

since rank additivity persists on subsets of C. The same gain holds
at L. Diminishing returns sandwiches both A and A+x between these
extremes. Subtracting the two equal gains gives

    r(A+x) − r(A) = r(C ∪ Y ∪ {x}) − r(C ∪ Y).

Thus a projected rejection is witnessed by the cheaper original labels
in A. The same proof works with any cheaper valid witnesses Y, even
without solving the projected instance. This allows recursively
produced support certificates to be lifted one level at a time.

[ProjectionLift.lean](../../LinearMatroid/ProjectionLift.lean) proves the
sandwich, equality of rank tests and global rejection from the explicit
rank and inclusion hypotheses. The specialisation to valid labels,
the counting and sampling arguments below are written proofs.

### A triangle explains the witness condition

Let C consist of one edge c, take P = {x} and let y be the third edge
of a triangle, with y < x < c. Edge x is valid but y is not. Contracting
c makes x and y parallel, so using y as a projected witness would
reject x. The true tree contains both x and y. Discarding an invalid
witness from a certificate may destroy its proof. Check eligibility
before using the certificate or recheck the lifted evidence.

### What the test buys

Suppose C is independent and P is complementary of rank k, so
r(C) = r(M) − k. If u labels outside C are invalid, solving just the
valid projection retains at most k of those valid labels. The residual
original problem therefore has at most

    |C| + u + k = r(M) + u

labels. This is a bound on residual size. An exact solve on all the
valid labels can cost almost a full recursive call. KPS avoid paying
for a full exact solution of every projection. Their schedule, changing
spokes, accumulated evidence and treatment of exceptions do real work.

When P and C together form a basis, validity is just a comparison
with the maximum weight among the C members of x's fundamental
circuit, with an empty maximum always passing. Elements of P itself
pass automatically. All these tests cost expected linear comparisons
by [set maxima](../../THEORY.md#verification-and-sampling). With bounded
support on C they are deterministic linear by direct scanning.

## A connection to random minors

Fix any independent P of rank k in M without using weights. Independently
sample labels outside P with probability p > 0 and take C to be the
optimum of that sample in M/P. Then C is independent over P. For each
outsider x other than C and P, validity above is exactly the Karger
rejection test in M/P. Indeed the sampled greedy prefix spans every
cheaper sampled label in the quotient. Consequently

    E[|C| + u] ≤ (r(M) − k)/p.

Here u counts invalid labels outside C, and elements of P are valid.
The identity behind the bound multiplies the expectation by p to
give E|C|, since passing the Karger keep test ignores x's own coin.
The sample need not have full rank. Crucially, after contracting C,
the **valid** projection has rank exactly k, even in that case. It
contains P and every valid label lies in cl(P ∪ C).
The expected original residual size after an exact projected solve is
at most k + (r(M) − k)/p.

This interpolates between ordinary filtering (P empty) and retaining
a prescribed rank-k problem. It gives control of the projected rank
and a sound way to use a random minor. It does not beat the balanced
case by itself. Even with full sample rank, paying for both a full
valid solve and the final original solve can already consume the
entire size budget.

## A deterministic idea worth retaining

KPS §§3.4–3.5 count possible histories and approximate many decisions
by testing a small set that distinguishes sufficiently different
histories. A part of this argument works for arbitrary matroids.
For fixed forest-like independent evidence F and fixed P,C as above,
compare the maximum in the C support to the maximum in the F support
for each label (handling absent spans and empty supports separately).
Each answer is determined by the maximum of a specified subset of
F ∪ C. For ties caused by a common member, its identity resolves both
memberships.

On s keys and m nonempty specified sets, at most binomial(m+s−1,s−1)
different lists of maxima can occur. This is the maxima counting idea
credited to Fredman in KPS. Record how often each key wins. If a
second list had the same counts, evaluate both lists using distinct
numerical ranks from the first order. Any change strictly lowers the
sum, contradicting equal counts. Consequently at most
O(log(number of lists)/δ + 1) fixed test coordinates distinguish all
pairs differing on at least δm coordinates. Take independent uniform
coordinates and union-bound the probability of missing each pair.
They may be found by exhaustive unweighted search.

A surviving approximate pattern can guide a schedule. Its guessed
answers alone never justify deleting a label. For general matroids the
open task is to make inexpensive approximate choices produce plentiful
independently checkable support, while paying for every recursive call.

[scripts/check_projection.py](../../scripts/check_projection.py) checks all 256 half-sample
masks on each of 300 small binary instances, including deficient samples,
and verifies the expected count by exact summation.
