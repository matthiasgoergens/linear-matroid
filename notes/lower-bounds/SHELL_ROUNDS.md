# One more round reveals almost n bits of a binary optimum

[Matrix translations at every height](MATRIX_ROUNDS.md) improve the fixed-round exponent and the leading constant for growing rounds.

Consider binary matroids given by a public matrix on n labels,
partitioned into two public bases. Allow arbitrary free computation.
For all sufficiently large even n there are distributions on strict
price orders with the following separation. All logs here are base two.

* With R rounds, even to name a family of at most 2^((1−ε)n)
  masks containing the optimum with constant probability, for any
  fixed ε > 0, requires the expected comparison bounds below.
* With R+1 rounds, **n+o(n) comparisons recover the exact optimum**
  on every order in the support.

For fixed positive R the lower bound is

    Ω(n L),    L = n^(1/(2·3^(R−1)−1) − o(1)).

For R = floor((log₅ log n)/2) we can take L = ceil(log n).
These are different priors for different round budgets. In particular,
O(n) expected comparisons require Ω(log log n) rounds even in expectation
for the list task, by truncation on this last prior. Neither claim is a
superlinear lower bound with unrestricted adaptivity.

In fact after R rounds of expected cost o(nL), the conditional Shannon
entropy of the optimum is n−o(n) bits. The same sequence works for
every fixed ε. A transcript can include private coins, and the list
can be an arbitrary function of it. Even another o(n) bits of advice
**after** the rounds can be absorbed by taking the union of lists.

## Hidden groups with many possible bases

Use the [lattice construction](LATTICE_ROUNDS.md#why-previous-rounds-cannot-reveal-the-next-split).
Replace the bottom pair by a group on 2b labels with matrix [I | A],
where b = ceil(log n) and A is invertible over the binary field.
We can choose A so the group has at least

    B = binom(2b,b)/4 ≥ 2^(2b)/(4(2b+1))

bases. Indeed, for any fixed b labels, being a basis requires an
appropriate square submatrix of A to be invertible. An independent
fair binary square matrix is invertible with probability at least
1/4 by exposing columns, since the product of (1−2^(−i)) for i ≥ 2
is at least 1−Σ_{i≥2}2^(−i). Conditional on this submatrix being
invertible, the probability the whole matrix is invertible is the
invertibility probability for the complementary size, by taking
the Schur complement. This is at least the unconditional probability
for the whole matrix. Conditioning A to be invertible therefore
preserves the lower bound for each choice. Average over choices.

Choose a uniform basis independently in each group. Visit its winners
in increasing public index, then the losers in decreasing index.
Greedy gives precisely this basis inside the group after the earlier
groups are contracted. A row and a column may have the same coordinate
index, so use distinct public indices 1 through 2b for this ordering.

Once a group is known, compare consecutive indices in parallel.
Index i is cheaper than i+1 exactly when i is a winner, regardless of
the bit at i+1. The rank gives the last bit. Thus 2b−1 comparisons
suffice in one batch even as b grows.

## A first lift for an arbitrary child

For fixed R we need almost linear volume in the number p of possible
directions at height one. The [earlier grouping trick](PREFIX_ROUNDS.md#keeping-the-fixed-round-exponent)
required a diagonal child. Here we use integer vectors of equal norm.
Take d = ceil(√log p) + 3 and q = ceil((dp)^(1/(d−2))).
Of the vectors in {1,…,q}^d some p have the same squared norm by
pigeonhole. Append a final coordinate 1 to each. Write N for the
new common squared norm.

On each side take labels (i,x), with 0 ≤ i < b and x an integer
point of [0,W)^(d+1), where W = ceil(4bqh(d+1)), h ≥ 2.
Include the identity in the parent square matrix. For every
direction u and every child one A[i,j], also include the entry

    row (i,x) to column (j, x + (b+j−i)u)

when in bounds. All shifts are forward and the parent is invertible.
For a chosen direction v make a child at each integer base point
z in [0,W−2bq)^(d+1), with

    rows (i,z+i v),      columns (j,z+(b+j)v).

The children are disjoint on each side and the omitted fraction
is at most 2bq(d+1)/W ≤ 1/h. Any two distinct labels share a child
for at most one v. Within a side the difference is a known nonzero
multiple of v if sharing is possible. Across sides it is (b+j−i)v.

Give either label (i,x) score v·x − iN. The score increment on a
shift of direction u is

    (b+j−i) v·u − (j−i) N ≤ bN,

with equality precisely at u = v by equal norms. The diagonal has
increment zero. All rows in a child have score v·z and all columns
score v·z+bN. Thus every supporting row of a used column outside
its child has strictly higher score than its child rows. Put unused
rows first, visit children in decreasing base score, and put unused
columns last. This isolates exactly A in each child by the
[block argument](LATTICE_ROUNDS.md#reading-a-matrix-in-blocks).

We can decode v in one batch. Compare the index-zero rows at base
points 2eᵢ and (2s−1)e_last for 1 ≤ i ≤ d, 1 ≤ s ≤ q. Scores
2vᵢ and 2s−1 are distinct and determine all coordinates. No
comparison touches the interior order of a child.

## Exposure and sizes

At each height j with child side size a, take p = aL choices and
hⱼ = ceil(log n)(j+1)². Use independent uniform choices at each
parent. For fixed R take the new lift at height one and the earlier
[field lift](LATTICE_ROUNDS.md#hiding-a-child-in-a-larger-matrix)
thereafter. For growing R use the earlier [integer lift](LATTICE_ROUNDS.md#a-two-dimensional-lift-with-explicit-constants)
at every height. All parent matrices contain the identity and only
forward shifts besides it. The bottom A need only be invertible.

Repeat independent roots in fixed order, padding any remainder by
parallel pairs in fixed order. After each batch expose one level
of choices in clean parents. Remove unused labels and children hit
internally by any comparison and expose their interiors. Every
comparison lies inside at most one clean parent, and can hit a child
for at most one of its p choices. It then costs 2a clean labels.
As in the lattice proof all choices in surviving children are fresh.
For Q comparisons the expected number of labels outside clean groups is

    ≤ n Σⱼ 2/hⱼ + 2 E Q/L + padding.

Here are details ensuring negligible padding and decoding costs.

* For fixed R write e = 2·3^(R−1)−1 and take
  L = floor(n^(1/e − (log n)^(−1/4))). The first side size b W^(d+1)
  has log at most log L + O(√log n log log n). At each subsequent
  height the field lift multiplies a by a field size at most 2p
  and by a box of log volume at most log p + O(√log n log log n).
  Thus the coefficient of log L starts at one and changes by
  e' = 3e+2. The root has size o(n). The dq decoding comparisons
  per parent at height one and the analogous direction queries at
  later heights are n^o(1) per parent, hence o(n) altogether since
  each parent contains at least L labels and R is fixed.
* For growing R the integer recurrence a' = 48hⱼ² a⁵ L³ gives
  log root size O(5^R log log n) = o(log n). The sum of the
  [decoding costs](LATTICE_ROUNDS.md#decoding-these-orders-with-one-extra-round)
  over levels is at most n Σⱼ 1/(96hⱼ²) = o(n).

Together with the final group comparisons this proves the upper
bound on the promise, without giving the decoder the exposure.

## Counting after the exposure

Given the exposure there are g clean groups with independent
uniform basis choices. Each complete mask has conditional probability
at most B^(−g). With 2bg ≥ (1−ε/4)n, any list of the promised size
succeeds with conditional probability at most 2^(−εn/2) for large n.
Thus constant success requires Ω(n) expected labels outside clean
groups, proving the lower bound. Also the expected conditional entropy
is at least E[g] log B, giving the assertion at cost o(nL), even
with the extra exposure. The ordinary transcript contains less information.

## Consequence for preparing splits

Fix an integer l ≥ 1. For a proposed X let

    D = (M|X)* ⊕ M/X,      H = X △ G.

Then **ν_D(H) = 2d(X)**, twice the true split deficit. Indeed
G − X spans M/X and G ∩ X is independent in M|X. The dual rank
formula gives nullity d(X) on X − G, and the other part has the
same nullity. Moreover ν_D(E) = n/2 + 2r(X) − |X| ≥ n/2 since two
bases partition the labels.

Take any fixed X admitting at least n/4 successive short circuit
removals in D, of size ≤ l each. This includes all splits with
t_l(D) ≤ n/4 by [peeling](../prediction/PEEL_SAMPLE.md), and
even allows a favourable choice of pivots. To **count** masks
draw a uniform n-bit mask U. Then X △ U is a fair independent
sample. By the [peeling tail](../prediction/PEEL_SAMPLE.md#one-thinning-step),
its nullity dominates Binomial(ceil(n/4),2^(−l)). Hence

    Pr[ν_D(X △ U) ≤ 2δn] ≤ exp(2δn ln 2 − n/2^(l+3)).

Use δ = 2^(−l−6). Even the union over exp(n/2^(l+5)) such splits
contains at most 2^((1−ε)n) successful masks for some fixed ε > 0.
Apply the list theorem to that union. It is harmless that the uniform
count includes nonbases. **The actual prior need not have independent
membership bits.**

Consequently preparing even this large a menu with one split of
deficit at most δn requires the same rounds and work as above.
The menu must be fixed by the transcript. The final choice within
it may use the entire price order in hindsight. This rules out constant-round linear work
for this route, including construction from the unweighted matroid
alone. Adaptive preparation with enough rounds remains open.

## Checks

[Lean](../../LinearMatroid/ShellRounds.lean) checks directional
separation, coordinate recovery, group decoding, the nullity
arithmetic and a list-counting inequality. The [checker](../../scripts/check_shell_rounds.py)
tests isolation and collision uniqueness on small lifts and the
flipped identity for all bases and splits of the selected leaves.
The asymptotic, entropy and probability arguments are written proofs.
