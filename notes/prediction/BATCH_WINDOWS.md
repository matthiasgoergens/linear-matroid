# Which wrong guesses can cancel together?

Two exchanges can work separately and interfere when applied together,
even when the two simultaneous replacements give a basis. Here is a
rule for counting cancellations safely. It is optimal among reorderings
that preserve the original fundamental comparisons outside the mistakes.
The rule is for scoring a proposed batch. It uses the true optimum in
the analysis, so by itself it does not tell us which batch to choose.

## A batch and its windows

Minimise in a strict order p. Let G be the greedy basis. Guess disjoint
sets C in and D out. Leave A = E − (C ∪ D) alone. Write

    U = C − G,    W = D ∩ G,    e = |U| + |W|.

Draw an arrow b → z for b in G and z outside G whenever G−b+z is a
basis. It points from cheaper to dearer. Call an order safe if it keeps
the order on A and respects every arrow except possibly W → U.

Build one order q as follows.

1. Put C ∩ G first and D − G last.
2. Leave A in order. For each c in U, place it in the gap immediately
   after its last incoming neighbour in A, using the first gap if
   there is none.
3. For each d in W, place it in the gap immediately before its first
   outgoing neighbour in A, using the last gap if there is none.
   Inside a gap put U before W. Break other ties publicly.

This is safe by construction. Let h be the number of labels of U
winning under q.

**Theorem.** Exactly h labels of W lose under q, and nothing changes
outside U ∪ W. No safe order can make more than h labels of U win.
Let H be the actual residual greedy answer on A after contracting C
and deleting D. Its disagreement with G on A satisfies

    s = |H △ (G ∩ A)| ≤ e − 2h − (|C|−r(C)) − (r(E)−r(E−D)).   (1)

Thus even a dependent batch can be useful. The h pairs need not be
identified by the algorithm. In particular, a batch of linear expected
size satisfying

    E[2e − 2h − (|C|−r(C)) − (r(E)−r(E−D))] ≤ 0.174 E[|C|+|D|]

on every order of every matroid would give expected linear comparison
optimisation by [batch prediction](BATCH_SPILL.md), provided choosing
it also costs expected linear comparisons. On the hard priors there,
the left hand side must be at least δ E[|C|+|D|] − o(n) for every
cheaply chosen batch. The actual score e+s can be strictly better.

## Why it works

Under any safe order an original loser outside U still follows every
member of its fundamental support, so it loses. For an original winner
b outside W, every predecessor in the new order is spanned by G−b.
Indeed a loser needing b would have to follow b. Thus b wins. The
two kinds of changes balance by rank. Equivalently, the
[reversed exchange graph](../exchanges/DOT_CELLS.md) has isolated
vertices everywhere outside the mistakes.

Take any safe order v. If q puts d in W before c in U, there must
be two untouched labels x and y in that order with arrows

    d → x,    y → c.

Here x is the first untouched loser needing d, and y is the last
untouched winner needed by c. They are distinct and the tie rule
guarantees their order. Every safe v must put d before x before y
before c. So q simultaneously attains every possible c-before-d
comparison across these two sets.

Now [match the disagreements](../exchanges/INVERSION_MATCH.md) between
v and q. Every c winning in v but losing in q is paired with a new
winner z in q that crosses it. This z cannot belong to W by the
preceding paragraph. It therefore belongs to U. The partners are
distinct, proving maximality even though the orders inside each
group may differ.

Finally apply the [exact batch identity](BATCH_SPILL.md#force-one-batch)
with q as the input. There are e−2h wrong guesses left, and neither
G ∩ A nor the actual residual answer changes. Dropping the remaining
nonnegative cancellation terms proves (1). One can repeat the process
using the new basis and order. Every positive pass removes at least
two errors. The maximality statement concerns a single pass with
the original arrows.

## The auxiliary problem has exactly e labels

Given G, contract G−W and restrict to U ∪ W. Optimise this rank-|W|
minor with the new priorities. This suffices to compute h, since
the contracted labels win and the omitted nonmembers lose under q.
All priorities needed by this minor come from extrema on A. We can
find the neighbours defining the windows by two batches of
[set extrema](../../THEORY.md#verification-and-sampling) in expected O(n)
comparisons, without sorting A. Compare anchors in the original order,
putting a before-anchor position before an after-anchor position at
the same label. Use sentinels for empty neighbour sets. This implements
the induced order on the mistakes, including when two distinct anchors
border the same gap. Each auxiliary comparison takes at most one
original comparison. In particular when |U| = |W| we can test h = |U|
by verifying U as the auxiliary optimum in expected linear comparisons.
This last test presupposes G. The partial prediction criterion above
never asks to compute h.

## Two graphic obstructions

Use binary columns written as integers, in the listed order. Each
column is a unit vector or the sum of two, so these are graphic
matroids with one vertex row omitted. Name each label by its value.

**Disjoint individual savings do not add.** Take

    1, 2, 4, 6, 8, 9, 3.

Here G = {1,2,4,8}. Try contracting 9 and deleting 1, or contracting
3 and deleting 2. Separately each gives h = 1 and s = 0. In fact
9 is the first outsider needing 1, and 2 is the last winner needed
by 3. Together the proposed replacements {9,3,4,8} form a basis.
But modulo 9 and 3 the remaining scan takes 4 and then 6, leaving
8 out. So s = 2 and the joint rule gives h = 1. The two shifts
compete for a single correction.

**Even iterating can miss complete cancellation.** On K₄ use

    1, 2, 3, 4, 5, 6.

Here G = {1,2,4}. Contract 5,6 and delete 1,2. Both deleted winners
must precede 3 and both promoted losers must follow 4. Thus h = 0
and the order already satisfies the rule. Yet 5 xor 6 equals 3,
and 4 remains independent. The residual answer is exactly {4}.
Cooperation in the span can achieve something no individual permitted
exchange can start.

## Checks

[Lean](../../LinearMatroid/BatchWindows.lean) proves preservation
outside the errors, the blocker implication, optimality given the
comparison implication, and the residual inequality counting changed
bits. It uses a list in reverse q order for the last statement.
Construction of the gap order, the comparison implementation and
the application to prediction are written arguments.

[Enumeration](../../scripts/check_batch_windows.py) checks 29,484
batches including Fano and Vámos, with positive h in 8,083. It checks
the optimum over every permutation on all 256 four-column binary
presentations, the smaller auxiliary scan in every case, and the two
graphic examples.
