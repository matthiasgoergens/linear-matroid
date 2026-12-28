# Many random projections for the price of small ordinary minors

[Thinning the rank profile](../exchanges/PROFILE_THINNING.md) couples every
release to one matching of errors. Merging m colour
projections removes at least a 1/m fraction of every prefix deficit
simultaneously, even when the answers overlap.

**[Certifying a sorted subset](../entropy/CHAIN_SANDWICH.md).** With u unsorted
labels, 3hu comparisons leave at most u/h known exceptions on the
chain. One ordinary minor suffices. This improves the total size of
the random projection solves from 2q to at most (1+1/h)q for any
fixed positive integer h, independently of the training rate.

Fix an n-element matroid of rank q, a reference basis B, and any
strict order of the keys. Colour the rows of B independently and
uniformly with m colours. For **each** colour class T we want the
minimum basis F(T) after contracting B − T, omitting the contractions.
The answers may overlap. The order is fixed before the colouring.

**Reduction.** Put L = max(2, floor(log₂ n)+1), d = ceil(log₂ L)
and D = Ld for n ≥ 1. For m ≥ D max(4, ceil(√D)), all answers
can be found exactly with

* expected O(n) comparisons, plus
* one ordinary minimum-basis solve per nonempty class T on a minor
  with at most 2|T| elements. The sum of these sizes is at most 2q.

The comparison overhead includes training and correcting every error.
There is no condition on the size of the joint nominee pool. In
particular a linear comparison solver on a minor-closed class gives
linear expected comparisons for the entire random batch in that class,
including laminar matroids of unbounded height. This is a result for
these specific random contractions. It does not handle arbitrary
families of laminar queries. No RAM time bound is claimed.

For arbitrary matroids, sorting the small instances gives expected

    O(n + q log(3 + q/m))

comparisons. Indeed charge O(log(2+|T|)) to each row in T.
The class containing a specified row has size distributed as
1 + Binomial(q−1,1/m). Apply concavity of log. For q = 0 skip all work.

## Fewer colours without sorting the training answer

We can replace the threshold in the reduction above by

    H = 1 + log* n,   b = ⌈log₂(2 + log₂(n+1))⌉,
    f = ⌈H log₂²(2H) (1 + ⌈log₂ b⌉)⌉,   D = max(b,f),
    m ≥ D max(4, ⌈√f⌉).

The expected overhead stays linear. The remaining calls are ordinary
minors with at most 2|T| elements each. This version does **not**
give the sharper (1+1/h)|T| size guarantee of the sorted version.

The distinction is what we ask about C. For a colour T we only
need to know who wins among the members of C after contracting
B − T. Even when these answers vary wildly with T, their **total
rank** is at most q. Their shared universe has expected size q/D.
This lets us answer all these questions together.

1. Train with probability 1/D as below. By the rank bound in
   [core repair](../repair/CORE_REPAIR.md#2-paying-for-rank) the projection
   F(S) costs expected O(n + f q/D) comparisons. Compute all the
   local nominees with the same table as below.
2. Run [one forest](../batches/JOINT_FOREST.md) on the restrictions to
   C − (B − T) of the contracted test matroids. Given C and the
   colours, these are fully specified without further comparisons.
   Unary win counts cost at most |C| + q bits. Thus we obtain all
   C_T together at expected cost O(b q/D + q).
3. Solve the same small ordinary minors on P_T as below. The
   proof of the cubic miss bound uses just the sets C_T. The
   expected number of wrong occurrence bits is at most
   2q D²/m². Summing by key can only decrease absolute error.
   Apply [count repair](../repair/CORE_REPAIR.md) once to the original batch,
   using fresh coins. The expected cost is O(n + 2f q D²/m²).

Each of the three overheads is O(n). The forest and repair bounds
apply pointwise on the true order, so using a pool chosen by earlier
comparisons is legitimate. [Lean](../../LinearMatroid/LocalRelease.lean)
checks the normalised budget in `projectionBudget` given the training
mean and the cubic bound. The composition is a written proof.

For example on laminar matroids this gives linear expected comparison
cost for the whole batch already at this smaller colour threshold.
For general matroids the union of the answers still need not certify
a constant fraction of the full optimum.

## Keep the witnesses local

We now give the original sorted version with the original L, d and D.

Choose training rows S independently at rate b = 1/D. Compute
C = F(S) by the [half restriction algorithm](CROSS_RELEASE.md#paying-for-all-the-test-solves)
with empty pool and d levels. Its expected comparison count is

    O(n + (n/2^d + d b q) L) = O(n).

Sort C once for another expected O(b q L) comparisons. For each test
use only the following additional nominees

    L_T = ⋃ { F(S ∪ J) − C : J ⊆ T − S, |J| ≤ 2 }.

Releasing rows preserves all old free winners. Hence L_T lies in
F(S ∪ T) − C and has size at most |T − S|. All nominees are global
winners, though they need not win the particular test.

Compute every L_T in **one** [splitter table](TABLE_ROUTE.md).
Contract C and use basis B − S as in [the lifting argument](PAIR_ENERGY.md#getting-the-reports).
Ask for all singleton nominees. Rows with different nominees already
have their pair answered by the two singletons. Group the other rows
by (colour, nominee), using this pair as the symbol in the artificial
first column. All real columns are shared. An edge with a real first
difference must lie in a single group. Conversely the entire tree path
between rows in a group stays inside it, since the artificial column
would otherwise be the earliest difference on that path. The path
property therefore recovers exactly the desired union separately in
each group. There are at most q rows and n+1 columns.

In M/(B − T) run greedy on just C using its known order, skipping
contracted elements. Call the result C_T. Solve the ordinary minor
restricted to

    P_T = (C_T ∪ L_T) − (B − T).

It has size at most 2|T|. Call its minimum basis A_T. A real winner
in C survives restriction to C. Every real winner retained in P_T
survives restriction to P_T. Thus

    F(T) − A_T = F(T) − (C ∪ L_T),
    |F(T) △ A_T| ≤ 2 |F(T) − A_T|,

where the second line uses |A_T| ≤ |T|. In particular there is no
need to augment a prediction of deficient rank.

## The local error is still cubic

Fix a colour, put p = 1/m, u = b+p−bp and condition on R = S ∪ T.
Each row of R independently belongs to T with probability α = p/u
at most 1/4. Training contains R − T. For a fixed x consider the
test sets A for which x wins on A but fails to win on R − A even
after adding any two or fewer rows **from A**. This includes every
possible miss, since extra training rows only help.

Two such sets A and H must share at least three rows. Otherwise
J = A ∩ H is an allowed local addition for H and (R − H) ∪ J
contains A. The [biased intersection bound](CROSS_RELEASE.md#where-the-cube-comes-from)
therefore gives conditional probability at most α³. Sum only over
x in F(R), whose size is |R|. Since E|R| = qu,

    E |F(T) − A_T| ≤ q p³/u²,
    E k ≤ 2 q D²/m² ≤ 2 q/D,    k = ∑_T |F(T) △ A_T|.

No independence between colours is required in the sum.

## Repair once for all colours

Take the direct sum of the full test matroids, with occurrences
(T,x) sharing the original key x. Predict the union of the tagged
A_T. There are at most q predicted occurrences, at most n keys and
possibly many more unpredicted occurrences. The following general
lemma, applied conditionally with fresh coins, gives expected cost
O(n + q + D E k) = O(n).

**Repeated-key repair lemma.** In any matroid on occurrences of n
keys with public ID tie breaking, an arbitrary prediction of a
occurrences with symmetric difference k from the canonical optimum
can be corrected in expected O(n + a + Dk) key comparisons. Neither
k nor an accuracy guarantee is needed by the algorithm.

Combine the four corners of [one-shot repair](../repair/SQUARE_REPAIR.md)
with the [key filters](../batches/LABEL_SQUARE.md). Here are the details where
the hypotheses differ. At each call measure N as the number of
predicted row occurrences plus the number of distinct outsider keys.
A key can contribute to both terms. Sample rows individually and
outsiders by key at the same rate s, using independent coins.

* On releasing rows, keep a row undecided exactly when it loses
  after its individual release alongside the sampled rows. For an
  unsampled row i, dropping i from the contractions either preserves
  their rank or decreases it by one. In the first case i becomes a
  loop. In the second case all old free winners persist and exactly
  one more occurrence wins. It is the cheapest augmentation of the
  old winners over the remaining contractions, with i itself eligible.
  Ask for all these minima at once, using the earliest eligible ID
  per key per set. Contract certified rows and all old winning outsiders.
* On restoring outsiders, keep a key if any of its outsiders wins
  upon restoring that key alone. For an absent key, test each of
  its occurrences against the preceding old prefix. The first success
  is a winner since earlier failures left the span unchanged.
  Outside the span of the old basis success is automatic. Otherwise
  check whether some fundamental support member is later. Check
  same-key members by ID for that occurrence. For the remaining
  members take one maximum over the union of support keys for that
  key. Delete failed outsiders and all old losing free rows.

Sampled items are read directly from the source answer. Compute both
incoming filters before applying their fixings. All four arrows cost
expected O(N) comparisons by shared extrema. In each direction the
survival test ignores the item's own coin. A sampled surviving key
accounts for at least one winning outsider occurrence. A sampled
surviving row is a losing row. The [corner error table](../repair/SQUARE_REPAIR.md#where-the-error-goes)
counts occurrences and holds unchanged, including the subtractions
for contracting winning outsiders and deleting losing rows. Hence
total child error is at most 2k pointwise. Expected total child size
is at most 2sN + 2k/s, counting each sampled side twice and using
the two survival bounds per direction. Fixed occurrences can only
reduce the number of remaining keys.

These are precisely the [size and cost recurrences](../repair/SQUARE_REPAIR.md#sizes-and-cost).
Sort distinct live keys at height zero and use public IDs within
each key. With the original n determining the depth throughout,
the bound follows from initial N ≤ a+n. This argument permits
dependent predictions, including those containing only part of a key.

## What remains

With the [sorted-core improvement](../entropy/CHAIN_SANDWICH.md) even half
rank gives a strict size contraction for the batch. The union of
exact test answers can nevertheless be tiny. In a
uniform matroid with q cheaper outsiders all tests take prefixes of
the same list, and the union size is the largest colour class.
A general optimisation algorithm needs a separate progress argument.

[Lean](../../LinearMatroid/LocalRelease.lean) proves the local intersection
and conditional cube at rational odds with extra training, and the
winner preservation implication for both restrictions. The expectation,
algorithm assembly and repeated-key adaptation above are written
proofs. The Python [prototype](../../scripts/local_release.py) takes an ordinary
minor solver and batch extrema oracles. Run the following checks with
Python 3.10 or newer. They use scans for extrema and check correctness,
not comparison counts.

    python3 -B scripts/check_local_release.py
    python3 -B scripts/check_key_repair.py
    python3 -B scripts/check_local_batch.py
