# Contract the local reports and solve on the shared pool

[Sharing the next training sample](SIBLING_POOL.md) improves the growth factor from 3 to (3+√5)/2 by paying for the union of the child pools.

Fix a reference basis B in an arbitrary n-label matroid, n ≥ 1.
Minimise in a fixed strict order. For T ⊆ B, let F(T) be the free
optimum after contracting B − T. Write

    U_h = ⋃_{|T| ≤ h} F(T),       G = F(B),       H = 1 + log* n.

**Theorem.** For any integer h ≥ 1 we can return a set W with

    U_h ⊆ W ⊆ G

in expected O(n 3^h log₂(2H)) weight comparisons on every input,
with an absolute constant. No oracle calls remain. For h ≤ 2 the
[direct search](TABLE_ROUTE.md) takes expected O(n) comparisons.
Only comparisons are charged.

This improves the [smooth colour bound](SMOOTH_COLOURS.md) from
5^h to 3^h. For example at h = floor(log₄ H) the new factor is
O(H^0.793 log₂(2H)), below the O(H log₂(2H)) general exact rate.
The old search bound at this h exceeded the general rate.

We also obtain **all the separate child answers** of a random
release experiment at one node with expected O(n) comparisons
using only O(H² log₂⁴(2H)) colours. The older linear-overhead
construction used a fourth power of its repair parameter. The
common random starting set is important. The theorem does not
return all answers for arbitrary specified sets T.

## What to do at one parent

Let q = |B|. Fix integers t ≥ 4 and m ≥ 8t. Use the
[smoothing experiment](SMOOTH_RELEASE.md) at p = 1/m and b = t/m.
Colour each row independently and uniformly with m colours.
Independently draw one common pilot A and the larger training
release giving a pool C, as in that experiment. Compute F(A) and C
exactly. In particular F(A) ⊆ C. For each colour class T we seek
F(A ∪ T). Put

    Y_T = F(A ∪ T) − F(A),
    L_T = ⋃_{i in T − A} (F(A ∪ {i}) − F(A)).

One batch of cocircuit minima gives all the local reports L_T.
Each is contained in Y_T, since releasing more rows only shrinks
the greedy predecessor sets. Smoothing gives

    E|C| ≤ 6bq,      E Σ_T |Y_T − (C ∪ L_T)| ≤ 10q/t.         (1)

Indeed each colour has product law at p, and m p²/b = 1/t.
There is no independence requirement across colours.

The previous algorithm estimated how many colours elected each
member of C by buying a subsample of entire child problems.
Instead form the following small problem for **each** colour.

1. Take the child minor with the unreleased rows contracted.
   Contract F(A) as well, leaving target Y_T.
2. Contract L_T. These labels are known winners in this child.
3. Restrict to the remaining available members of C and solve
   exactly. Adjoin L_T to this answer to make a forecast D_T.

The order of operations lets us perform the expensive part on
**only the keys of C**. No comparisons with the local reports are
needed there, even if most of the reports lie outside C.

Contracting known winners preserves all other greedy decisions.
Restricting the resulting minor preserves all winners it retains.
Thus D_T misses exactly Y_T − (C ∪ L_T). The restriction may
lower rank, so |D_T| ≤ |Y_T| and

    Σ_T |D_T △ Y_T| ≤ 2 Σ_T |Y_T − (C ∪ L_T)|.                (2)

Finally repair the forecasts on the full children after contracting
F(A). Sum predicted wins by key. The absolute count error is at
most the left side of (2). Exact counts recover every separate
answer by unweighted search. Any feasible tuple with those counts
has the same total cost as the tuple of unique optima, so attains
the minimum separately in every component.

## Pooling a level of the search

At most N parents use the same n weight keys. Each has rank at
most n. Apply the construction independently at each, with the
same t,m. We can condition on the entire input to this level.
Write P = H log₂²(2H). The following is a bound on expected
comparisons for the whole level:

    O(n [log₂(2+N) + PN(b+1/t) + bN H log₂²(2H+Nm)]).        (3)

* The training solves have expected total rank at most 8bNn.
  Use zero forecasts. For the final correction use (1) and (2),
  giving expected count error at most 20Nn/t. In each case apply
  [sparse count repair](../repair/ROOT_REPAIR.md) once across
  all parents at cost O(n + P times expected error). This bound
  allows arbitrarily many occurrences. The intermediate singleton
  nominations use at most Nn sets on n keys and cost expected
  O(n log₂(2+N)) by [shared minima](../../THEORY.md#verification-and-sampling).
* The restricted problems from step 3 use at most Nm occurrences
  per distinct key, on a union of expected size at most 6bNn.
  Given these problems, use [dense count repair](../repair/HYBRID_PASSES.md)
  on this union with zero forecasts. The total rank divided by
  the number of keys is at most Nm. Skip an empty union. Replacing
  the local iterated logarithm by H gives the last term of (3).

Both repair algorithms have pointwise bounds, so choosing the
pools using earlier answers causes no conditioning problem.
At N = 1 take t a power of two between 8P and 16P and m = t².
Then b = 1/t and (3) is linear.

## Growing the search

Put l = ceil(log₂(8P)), d₀ = 0. At depth j use

    N = 2^dⱼ,      t = 2^(dⱼ+l),      m = t² 16^j,
    d_{j+1} = 3dⱼ + 2l + 4j.

Then Nm = 2^d_{j+1} bounds the next population. By induction

    dⱼ + 2l + 2j ≤ 2l · 3^j.                                  (4)

In (3), PN/t ≤ 1/8 and bN = 2^(−l)16^(−j). The dense term is
O(16^(−j) H (3^j l)²/P) = O(1), since l = O(log₂(2H)).
Thus only the shared minima term grows, and the total at depth j
is O(n 3^j log₂(2H)).

Start at B. For each child contract its known free winners in the
parent and keep the rows still frozen as a basis. A further release
returns exactly the additional winners beyond those already known
on the path, by [release lifting](PAIR_ENERGY.md#getting-the-reports).
Record all winners. After h−2 levels for h ≥ 3, run the
[tall pair search](TALL_TABLE.md) on the frontier in expected
O(n log₂(2+N)) comparisons. For a witness of size at most h,
at each level follow the colour of a still missing row, or any
child if none is missing. Each step incorporates at least one
required row while any remain. At the end at most two more are
needed. Every recorded label wins globally and every witness
is covered by monotonicity. Sum the geometric bound through the
frontier to obtain the theorem.

In particular, if at every remaining minor one can choose B in
expected linear comparisons with expected |U_h| ≥ δn for a
fixed δ > 0, repeat after contracting the reports. The expected
remaining size decreases geometrically. This yields the same
asymptotic exact bound for that class using a common upper bound
on h. There is no such general coverage guarantee here. In a
uniform matroid with the reference rows all more expensive than
a disjoint optimal basis, the union contains just the first h
winners for h up to the rank.

## Verification

[Lean](../../LinearMatroid/PoolRelease.lean) proves the exact miss
identity, the bit-error bound (2) on an arbitrary child with its
known winners, and the schedule inequality (4). The identification
of nominees, sampling estimates, solver cost composition and tree
algorithm are written arguments using the results linked above.
