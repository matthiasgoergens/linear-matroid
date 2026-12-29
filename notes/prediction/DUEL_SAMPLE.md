# How few labels can distinguish two approximate bases?

[A fixed outsider pool](PROBE_POOL.md) makes the inspection size independent
of the distance for fixed error radius, with a quadratic bound over a field.

Let B and H be bases at distance d = |B − H| > 2k, and let G be
the minimum basis with ties broken consistently. We want to disprove
at least one of |G − B| ≤ k and |G − H| ≤ k. Neither need be true.

**Theorem.** In every matroid we can choose, before seeing any weights,
a set of

    O(√(d (k+1) log(ed/(k+1))))

labels in the symmetric difference that suffices. Write m for this
bound. For fixed k this gives a deterministic O(√(d log(ed))) comparison
test. More generally O(m log(k+2)) deterministic comparisons suffice,
or O(m + (k+1) log(m+2) (1+log log(m+2))²) in expectation.

The inspected fraction tends to zero whenever k = o(d). The comparison
bounds need not be sublinear throughout that range. At k = 0 use a
single symmetric exchange instead.

## First reduce to two disjoint bases

Contract the intersection and restrict to the symmetric difference.
In this minor the two centres are disjoint bases of size d. The error
of each centre can only go down, by the [local completion lemma](LOCAL_LIST.md)
with the entire symmetric difference inspected. Henceforth B and H
denote these reduced bases and r is rank in this minor. In particular,
a loser below need only lose **in this minor**.

Set h = 3k+1. For d < h inspect all 2d labels and compute the optimum.
Otherwise choose an integer t with 1 ≤ t ≤ d.

## If dependencies concentrate

Search for a set of at most t+h labels with nullity at least 2k+1.
If one exists, trim it to nullity exactly 2k+1 by taking the first
prefix reaching that value in any enumeration. Compute the optimum
of its restriction. The 2k+1 rejected labels still lose in the reduced
problem, so one centre misses more than k of its members.

This costs O((t+h) log(k+2)) comparisons. Solve in the reversed dual
of the restriction, of rank 2k+1. Recursively halve the input, retain
only each half's greedy winners and merge their sorted lists by greedy.
Every discarded label is spanned by cheaper retained labels. A merge
on b labels costs O(min(b, 4k+2)), so levels above block size 4k+2
cost a geometric sum. The expected alternative follows by applying
[prediction repair](../repair/REPAIR.md) with any basis in that dual. The same
bounds apply in the small d case.

## Otherwise there are many useful rows

Fix h outsiders S ⊆ H. Think of B as rows, although no representation
is needed. For the set U ⊆ B of rows still contracted, put

    g(U) = r(U ∪ S) − |U|.

Exposing x in U removes it from U. This increases g by one exactly
when removing x from U ∪ S leaves rank unchanged. Call these rows
useful and write D for their set. The others are coloops in the
restriction to U ∪ S. They remain coloops as we remove them, so

    g(D) = g(U).

If g(U) ≤ k then D ∪ S has nullity h − g(D) ≥ 2k+1.
Thus **more than t rows are useful** whenever the gain is still too
small. This is where the first case pays for the second.

## Sample robustly against the unknown cheap prefix

Choose a uniform sample J from B by s independent draws with replacement,
ignoring repeats. We want, simultaneously for every S as above and
every T ⊆ B of size at most h−1,

    g((B − J) ∪ T) ≥ k+1.                                  (1)

T represents cheap basis labels that we may have to put back. It
suffices to check sets of exactly h−1 by monotonicity. Assume t ≥ 2h,
using the full test if d < 2h.

Fix S,T and start at U = B. Ignore draws in T or already exposed.
Until success at least t/2 useful rows are available outside T.
Use potential 2^(k−g(U)) while g(U) ≤ k and zero thereafter. Each
useful draw outside T at least halves it. Hence the failure probability
is bounded by the final expected potential, at most

    2^k (1 − t/(4d))^s ≤ 2^k exp(−st/(4d)).

There are at most (ed/h)^(2h) choices of S,T since h ≤ d/2.
Take

    s = ceil((4d/t) (k ln 2 + 2h ln(ed/h) + ln 4)).

The probability of any failure is at most 1/4. Repeat with H and B
exchanged to obtain K ⊆ H. Both tests can be checked by ranks alone.
Exhaustive search therefore gives deterministic sets. Pad each to at
least h labels if necessary. These searches may be expensive in time.

## One selection decides the duel

Inspect J ∪ K. Stop the conceptual cheapest-first scan as soon as one
side reaches h labels. Equivalently, select the h-th cheapest on each
side and compare them. Suppose H reaches h first. Let S be those h
labels and T the preceding labels from J. The local B test contracts
B − J. After this prefix its greedy winners from H number at least

    r((B − J) ∪ T ∪ S) − |B − J| − |T| ≥ k+1

by (1), since at most |T| winners came from J. Discard B. If B reaches
h first, discard H. This uses O(s+h) comparisons regardless of the
order. No probability of error remains.

Take t = max(2h, ceil(√(d h ln(ed/h)))). This is at most d for d ≥ 2h,
and t+h and s+h are both O(m), proving the theorem.

## What it buys

For fixed positive k, a list of O(√(n/log(en))) candidate bases on n
labels can now be reduced in O(n) deterministic comparisons to one
prediction with at most 3k misses if any candidate had at most k.
Duel only pairs farther than 2k apart. At termination a good candidate
still survives and every survivor is within 2k of it. Expected linear
repair then suffices. We still need a way to generate a useful list.

[Lean](../../LinearMatroid/DuelSample.lean) checks the unit increment, the
direction of the coloop identity needed here, the useful-row lower
bound and the one-step potential inequality. The sampling, union bound,
selection and comparison accounting above are mathematical proofs.

[Choosing the cheap outsiders first](DUEL_RACE.md) reduces the expected
comparison bound at fixed radius to O(√d) with certified retries.
