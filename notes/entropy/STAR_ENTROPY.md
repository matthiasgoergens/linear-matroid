# Learning any graph of comparisons in O(n + H)

**Application.** [Exchange packing](../exchanges/EXCHANGE_PACKING.md) gives a
dual test for whether a cheap graph can predict the optimum.

A known graph on n labels is oriented by a hidden strict order. Write X
for the vector of requested directions, H for its joint entropy in bits
under a known prior. Arbitrary pairs may be compared. Structural and
probabilistic computations are free.

**Theorem.** There is an always correct algorithm using O(n + H)
expected comparisons over the input and internal coins. Given any
distribution w on orientations there is also an always correct
randomised algorithm costing on each order with answer x

    O(n + log₂(1/w(x)))

in expectation over its coins. Thus a menu of exp(O(n)) orientations
suffices for linear comparisons on every covered order. The entropy
term in the prior bound is necessary by binary coding. Even a single
possible answer can need n−1 comparisons for certification, for
example a star with the centre promised to be the minimum.

Two changes sharpen [the depth bound](GRAPH_ENTROPY.md). We keep
information from failed guesses. We also track how much information
a random sample contains, so bits shared by many guesses can pay
for work without being spent again at the next level.

## Batch reports

Use a rectangular matrix with one label per row and one per column.
An entry is a requested comparison or a fixed constant. A label may
occur on both sides. A graph fits in an n by n matrix by assigning
each edge to one cell. A row is a bit string.

Given marginal distributions for at most n rows of length at most n,
and a positive integer k, spend O(n k) expected comparisons to
obtain the following reports.

* Identify and check every string of probability at least 2⁻ᵏ.
* Count all other strings as misses. **Report the search leaf even
  on a miss.** Each miss leaf has probability at most 2⁻ᵏ.

For one row keep positive-mass candidates consistent with the tests
so far, with original probabilities. Stop with a miss if their total
mass is below 2⁻ᵏ. If an atom exceeds three quarters of their mass,
test that string in full. On equality identify it (flag a miss if
light), otherwise discard it. In all other cases follow heavier
children in the binary trie until the first prefix with at most
three quarters of the mass. It still has more than three eighths.
Test that prefix and continue on the indicated side. Each continuing
step retains at most three quarters, so depth is O(k). A heavy
string always reaches its full equality test.

A prefix test compares the centre with the maximum prescribed cheaper
neighbour and minimum prescribed dearer neighbour. Ignore fixed cells
and empty sets. Prepare extrema for all branches of all rows together.
There are n·2^O(k) sets on at most n column keys. The
[set maxima bound](../../THEORY.md#verification-and-sampling) and its reverse
give the claimed cost including the actual walks down the trees.

## Splitting a side

Fix p = 1/16. Split n rows with at most n columns as follows.

1. Sample rows A independently at rate p and recursively learn
   their full contents X_A.
2. For each outside row forecast its marginal given A and X_A.
   Choose k **before** sampling, the smallest positive integer for
   which the expected number of misses is at most pn. This exists
   by finiteness and is computable from the prior. Run the batch,
   obtaining reports Y and the set F of misses.
3. Recursively learn rows F with the posterior given A, X_A, Y.

The children retain all columns. A column split works symmetrically.
Keep only returned answers from recursive calls, forgetting internal
traces. Let M be the expected sum of individual report entropies
conditional on A and X_A. Words with probability below 2⁻⁽ᵏ⁻¹⁾ reach
leaves of probability at most 2⁻⁽ᵏ⁻¹⁾. By minimality of k,

    (k−1) pn ≤ M.                                             (1)

For k = 1 this is automatic. We need to pay for M even when reports
are highly correlated.

## Three entropy accounts

For the current matrix X put

    Φ = H(X) + R + C,

where R is the entropy of X_T for an independent rate-p row sample T,
averaged over sample identities. C uses columns. Thus Φ ≤ 3 H(X).
Use the same definition at each child under its own posterior.

Each account dominates the expected sum of the corresponding child
accounts. For R fix A and an independent T. The first child contributes
H(X_{A∩T}). The second contributes on average

    H(X_{F∩T} | X_A,Y) ≤ H(X_T | X_A,Y),

since F is known given the reports. This coupling works because T
is independent of the actual algorithm. For C restrict columns
instead, and for H take the whole matrix.

More precisely, the H account saves H(Y | X_A) for fixed A since
reports are functions of X. The R account saves at least the following
quantity by dropping Y from the conditioning:

    D = E [ H(X_T) − H(X_{A∩T}) − H(X_T | X_A) ].

This is the mutual information between the samples beyond their
literal intersection. Inside averages over sets treat identities
as fixed.

## Paying for correlated reports

For fixed A,T put B = T − A. The excess of summed marginal entropies
over joint entropy cannot increase under separate functions of each
coordinate given X_A. Indeed in chain order each excess term is
mutual information with preceding coordinates, so use data processing.
Apply this to reports of B and bound their joint entropy by that of Y:

    ∑_{i∈B} H(Y_i | X_A) ≤ H(Y | X_A)
        + ∑_{i∈B} H(X_i | X_A) − H(X_T | X_A).

The left side averages to p M. The crucial identity is

    E ∑_{i∈T−A} H(X_i | X_A)
      = E ∑_{i∈T−A} H(X_i | X_{T−i}).

For each i, conditional on i in T but outside A, both conditioning
sets have the law of a rate-p sample of the other indices.
The right side is at most

    E [ H(X_T) − H(X_{A∩T}) ]

by revealing the intersection first, then the rest one at a time.
Conditioning on all other rows only decreases each term. Thus

    p M ≤ E H(Y | X_A) + D ≤ Φ − E[Φ₁ + Φ₂].                (2)

For a column split interchange R and C. By (1) and (2) the batch
cost is O(n + Φ − E[Φ₁ + Φ₂]), since p is constant.

## Accounting for both sides

At a square of side n split rows, then split columns separately
inside each of the two strips before recursing on smaller squares.
Execute the first strip completely before designing the row reports.
The second strip uses the resulting posterior. Each column split
has n columns, so the three batches together cost O(n) plus a
constant times the potential drop across the round.

Pad each grandchild with fixed entries to a square of side
max(rows,columns), requiring no new keys. This leaves all accounts
unchanged. Empty rectangles may be discarded. The expected sum
of sides is at most

    2 E(|A|+|F|) + 2·(pn+pn) ≤ 8pn = n/2.

Stop after ⌈log₂(n+1)⌉ rounds on any path, using the original n
for the cutoff. Sort remaining keys locally. Their expected total
count is at most two, so this costs O(log(n+1)) in expectation.
Sort also on null conditioning events. Answers are exact on all
orders since unverified rows go to the repair call. Side costs sum
geometrically and potential drops telescope from at most 3H.

## Pointwise and adaptive forms

For each order with w(x)>0 subtract K(n + log₂(1/w(x))) from the
comparison count, for a sufficiently large absolute K. Against every
prior on these orders the expected penalised cost can be made
nonpositive by the theorem and the cross-entropy inequality. Finite
minimax gives one mixture of exact trees doing this on each order.
Cache repeated comparisons to work with finitely many trees. All
trees are correct even off support. No efficient compilation is claimed.

Apply the pointwise theorem afresh to adaptively requested graphs.
If total vertex count is V, ordinary comparisons cost C₀ and the
sum of forecast surprises is S, the expected cost on each order is
O(C₀ + V + S). Only expose answers to the client. In particular
the [script and circuit reductions](GRAPH_ENTROPY.md#adaptive-requests-with-a-pointwise-guarantee)
now allow **exp(O(n)) scripts** or **O(n) bits of surprise** per
minor. A script may use all ordinary answers so far.

This still requires choosing the graphs. A basis has at most n bits
of entropy, but the comparisons that would certify it depend on the
unknown basis. The theorem does not permit choosing a graph using
that hidden answer.

## Formal scope

[Lean](../../LinearMatroid/StarEntropy.lean) proves the overlap identity and
thinning factor for arbitrary natural-valued scores using the exact
product weights 225,15,15,1 for two masks. Common denominators give
the rational identities and finite linearity extends them to real
scores. Lean also checks the cost implication from the stated
entropy inequalities, round accounting, volume bound and telescoping
in common integer units. The entropy inequalities themselves, the
algorithm and minimax are written proofs.
