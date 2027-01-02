# A small training set and exact singleton predictions

[A moving band of winners](MOVING_BAND.md) makes the order of this error sharp even with all bounded local additions, on two binary bases.

[A padded colour test](SIBLING_POOL.md) applies this lemma once to prepare all the training problems for the next level.

The [algorithm](SMOOTH_COLOURS.md) uses the following sampling
lemma to cover **every fixed release size**. The key change is
to randomise the density of a common starting set. A new winner
that would otherwise cost us one error per row can then be
charged to at most one point on a grid.

## The lemma

Let F map subsets of q rows to sets of labels. Assume only

    F(X) ⊆ F(Y) for X ⊆ Y,       |F(X)| = |X|.

Write + for union, including addition of singletons. In the matroid
application F(X) is the greedy answer after contracting the other
rows of a reference basis, omitting the contractions. For a row i
outside X, call the sole member of F(X+i) − F(X) its nominee at X.

Let t ≥ 4 be an integer, 0 < b ≤ 1/8, p = b/t. Choose j uniformly
from t,...,2t−1 and put a = jp. Conditional on j, take independent
product samples A,T,R,D,E of the rows with respective rates

    a, p, r, b, b,      where r = 1 − (1−4b)/((1−a)(1−p)).

Thus U = A+T+R has rate u = 4b independent of j. We have b ≤ r ≤ 4b
since a+p ≤ 2b and (1−a)(1−p) ≥ 1−2b. Overlaps are allowed.
Put Z = A+R. Use the training pool C and local reports L given by

    C = F(Z+D+E),      L = F(A) ∪ ⋃_{i∈T} F(A+i).

**Theorem.** The expected number of misses satisfies

    E |F(A+T) − (C ∪ L)| ≤ 10 q p²/b.                         (1)

C has expected size at most 6bq. Every label in L really belongs
to the particular answer F(A+T). The training pool need not have
this property. We never have to order the members of either set.

## Proof

Fix a missed label x. It wins on A+T, loses on Z+D+E, and
loses on A+i for every test row i. In particular it loses on Z.

### 1. No test row nominates x at Z

Condition on j, A and R+T. Within R+T the test is a product
sample of bias α = p/(r+p−rp) ≤ p/b ≤ 1/4. The training set R
contains the relative complement of the test.

For each possible x the test masks that win on top of A and
lose on top of A plus the complement even with any one row
restored form a two-intersecting family. Indeed if tests X,Y
share at most one row then X is contained in the complement of
Y plus that row. A miss in this case belongs to that family.
The [biased square bound](GROUP_COLOURS.md#why-it-suffices-to-train-on-one-extra-group)
gives probability at most α². Only the fixed labels of F(U)
can win. Averaging |U| = 4bq in expectation gives at most
**4q p²/b** expected misses here.

Otherwise choose a test row i nominating x at Z. It lies outside Z.
Separate the two possibilities according to whether deleting i
from U keeps the win. A union bound over possible i suffices.

### 2. The win survives removing i from U

Condition on j,A,R. For each x outside F(Z), let I be all its
nominators at Z and let d = |I|. We need some i in I to be in T,
every row of I to be absent from D, and both

    x ∈ F(Z + (T − i)),       x ∉ F(Z+E).

Given i in T the remaining test is dominated by a fresh rate-p
sample T′, independent of E. Hence the conditional probability is
at most

    d p (1−b)^d Pr[x ∈ F(Z+T′) − F(Z+E) | j,A,R].

The prefactor is at most p/b by (1+db)(1−b)^d ≤ 1.
In particular the same prefactor bound applies to all labels
**before** summing the probabilities.

Condition further on T′+E. The test T′ has conditional bias at
most 1/t there. For a fixed x, winning subsets with losing
complement are intersecting. Their probability is at most 1/t.
Indeed assign each row independently to one of t disjoint colours,
each with probability equal to this bias, leaving unused probability
unassigned. At most one colour can win with losing complement.
The actual E contains the complement. Only F(Z+T′+E) need be
counted, and its expected size is at most 5bq, since Z+T′ has
rate 4b. This case therefore costs at most **5q p²/b**.

### 3. The win disappears on removing i from U

For each row i condition on i in T and on U. The label is now
fixed. It must be the unique x in F(U) − F(U − i). Crucially,
**j is still uniform**. For each j the probability of i in T is
p, and the other rows belong to U independently with probability
u regardless of j.

For this fixed U,i,x let h(s) be the chance x wins when i is
released together with a rate-s sample of U − i. This is an
increasing function taking values in [0,1]. Conditional on j as
well, the other rows of U are in A independently at rate a/u and
in A+T independently at rate (a+p−ap)/u. Since i is in T,
the necessary event

    x ∈ F(A+T) − F(A+i)

has probability exactly h((a+p−ap)/u) − h(a/u), by nesting.
This is bounded by

    h((j+1)p/u) − h(jp/u).

The sum over j telescopes to at most one. Equivalently, use the
same uniform random numbers for the other rows at every grid point.
An increasing event can change across at most one of these intervals.
Averaging gives at most 1/t. Multiply by p for i in T and sum
over the q possible i, giving **q p²/b**. This proves (1).

The fixed rate of U matters. Without it the conditioned nominee
and hence the function h could change between grid points. The
two extra samples D and E also serve different purposes. D pays
for the number of possible nominators and E pays for the remaining
win after i is removed.

## Checks

[Lean](../../LinearMatroid/SmoothRelease.lean) checks the event
split, uniqueness of a grid charge under the coupling, the interval
inequality, the guard estimate, the disjoint-colour implication and
the final arithmetic. [GroupColours](../../LinearMatroid/GroupColours.lean)
contains the conditional square theorem. The distributional
conditioning and summing over labels are written proofs.

[Exact checks](../../scripts/check_smooth_release.py) enumerate
all 2,053 rank-three matroid basis families on six labels, using
one seeded basis and order per family. They sum rational probabilities
of sample masks and compare the direct pivotal mass against the
coupled calculation for each upper set and row. All three cases
occur. The proof itself uses only monotonicity and unit size growth.
