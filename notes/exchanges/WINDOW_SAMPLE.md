# Count the candidates outside the obstruction too

[Two positions per label](TWO_SLOTS.md) gives a matching bound
when the two orders agree on one shore. Choosing an order separately
for each obstruction helps, but a strongly connected binary example
defeats even that test.

We want a large matching of inversions inside both surviving
component partitions after deleting k labels. Here is a test that
works inside **arbitrary leaves** of a [rank split](RANK_SPLIT.md).
It lets us pay for a large number of troublesome exchanges by their
rank. It does not require a choice of intermediate basis.

The key is to keep *all* candidates in a sampled scan. Counting only
those in a Hall obstruction suggests a square-root loss. The remaining
candidates have to pay from the same budget when their column is red.
That gives a linear bound in the rank charges.

## The test

As usual contract common winners and delete common losers, leaving
two complementary bases of size n for strict orders P and Q. Delete
k exceptional labels from their reversed exchange graphs, h of them
from the Q basis. Call surviving components rows and columns,
respectively. A pair x,y is allowed when it shares both parts and
x precedes y in P while y precedes x in Q.

Use the whole surviving ground or any leaf of a rank split. In this
leaf the P and Q basis labels are X and Y, of sizes x and y.
A and B fix all exterior labels, including exceptions, according
to the respective bases. Thus X wins in A under P and Y in B under
Q. Their fundamental graphs at these bases are induced. Write d
for the largest **symmetric difference** of A and B answers in
any common order.

Choose a set U ⊆ Y of targets. For any t in X and u in U sharing
both parts, require

    if u precedes t in Q then t precedes u in P.

We will match into U alone. Let I = Y − U. Charge two quantities.

* a counts I winners in A scanned in Q order on X ∪ I.
* Colour columns red or blue. Write Xᵣ for red candidates and Uᵦ
  for blue targets. Let b be the maximum over colourings of

      r_B((Y − Uᵦ) ∪ Xᵣ) − |Y − Uᵦ|.

The second charge is a rank across columns after contracting all
the other Y labels. In particular b is zero if no B exchange
from U crosses columns. It can be small even when many cross.

**Leaf theorem.** At least y − 2d − 2a − 4b allowed pairs can be
found in the leaf. For a split tree of total price p, summing gives
at least

    n − h − 2k − 4p − 2 Σ a − 4 Σ b

pairs. Indeed the local d values sum to at most k+2p. No splitting
is required to apply the theorem. The charge b can also be replaced
by its mean under independent fair column colours in the written
proof.

For example take a P interval as a leaf. Put all its X on the
left of a cut and let U be the Y labels to the right. The condition
on U is automatic. If the Y on the left have no reversed A
exchanges inside this leaf they cost zero, since their supports all
precede them in Q. The B exchanges from U inside the leaf all
reverse in P, so b = 0. More generally U can be scattered, and
different leaves can choose different cuts or swap the roles of
the two orders (with the corresponding change of shore counts).

## Proof

Take D ⊆ X and S ⊆ U with no allowed pair between them. Colour
columns independently and fairly. Omit just the **blue members
of S**. Scan all remaining labels in Q order. Let f(t) indicate
that t wins in A. Call the other candidates N = X − D.

**The red budget.** At most w = (d+x−y)/2 A winners are absent in B.
Indeed a common scan on a restriction is an initial segment of a
common full scan, for which the one-sided count follows by subtracting
the basis sizes. In B, delete all nonred X. This preserves red
winners. All retained Y win by restriction from Q. The number of
red winners is therefore the rank increment of Xᵣ over the retained
Y, at most b by diminishing returns. Hence

    red winners of A in D + red winners of A in N ≤ w+b.

**Independence at a candidate in D.** The reference X is still
present in full. The [zero crossing theorem](IMPROVING_CUTS.md)
computes each A bit just from its row, since the remaining reversed
A exchanges stay inside rows. Within the row of t in D, a member
of S sharing its column must follow t in Q. Otherwise the condition
on U makes an allowed pair. Thus f(t) is independent of the colour
of t's column. No independence is asserted for N.

**The saving.** All x positions of the A basis must be filled.
At most a go to I, since removing the remaining targets preserves
their wins. At most |U|−|S| go to U outside S and at most |Sᵣ|
to S. Among N at most |N|−|Nᵣ| are blue. Consequently

    |D| + |Nᵣ| ≤ wins in D + red wins in N + a + |U|−|S| + |Sᵣ|.

The expected number of wins in D is twice the expected red count
there. Thus the first two terms on the right together cost at most
2(w+b) in expectation. Taking means and doubling yields

    |D| + |S| + x ≤ 2|U| + 2a + 4(w+b).

In particular the matching has size at least

    x + |U| − max(|D|+|S|) ≥ y + |I| − 2d − 2a − 4b

by bipartite matching duality. Dropping the favourable |I| gives
the stated bound. The |Nᵣ| term matters. Omitting N from the scan
and contracting it first would leave a red budget but could lose
the entire saving.

### A choice after seeing the obstruction

One may instead start with an obstruction D ⊆ X, J ⊆ Y. Choose
S ⊆ J whose members in the same cell as any t in D follow t in Q.
Only S is sampled. Use I = J − S and U = Y − I above, with b
computed using just blue S. The same calculation works because
the precedence condition was used only on D × S. To bound
the matching this way one needs a bound for every obstruction.
In particular a label of J can be left unsampled at no charge if
it never wins under Q on X ∪ I.

## Low rank can replace a large cover

In binary coordinates take y₁,...,yₘ and h independent. Use xᵢ = yᵢ
for the first half of the indices and xᵢ = yᵢ + h for the second,
with m even. Add g = h + the sum of the first half of the y labels.
In P put h first, then consecutive pairs xᵢ,yᵢ, then g. In Q put
g first, then all Y, all X, then h. These prefixes give the claimed
complementary bases. Remove h,g. In A the pairs are parallel.
In B each second-half x has its own y and all first-half y in
its support. The reversed graphs both consist of isolated pairs.

Use U = Y. The condition holds since only diagonal pairs share a
cell. All the off-diagonal B exchanges cross columns and form a
complete bipartite graph needing m/2 vertices to cover. Yet b = 1.
Modulo the unremoved Y every red x is either zero or the same sum
of omitted first-half coordinates. The matching is actually perfect.
This illustrates the charge, without claiming that the example is
hard for other methods.

The general problem remains open. For instance if many Y precede
same-cell X in both orders and win when scanned alongside X, paying
for all of them through a can be expensive. The rank-splitting
price must also be controlled.

[Lean](../../LinearMatroid/WindowSample.lean) checks the sampling identity
for arbitrary reciprocal integer probabilities, the fair-colour
count with the N term (`linearLoss`), the leaf arithmetic and the
sum over leaves. The rank interpretation, construction of the local
bits, matching duality and example are written arguments.
