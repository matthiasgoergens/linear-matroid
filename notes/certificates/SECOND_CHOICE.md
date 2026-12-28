# Two nominations for the price of one suspension round

[Sparse binary layers](PROJECTION_LAYERS.md) limit the union of
small projections even when the release limit grows linearly
with n for each fixed degree parameter. The obstruction holds
in both polarities at a fixed reference.

At a reference basis B, give each row b its own label and all
exchangeable outsiders. Minimise in strict order. Suppose h outsiders
H are temporarily deleted. In expected O(n) comparisons we can find
sets V and L with the following properties.

* Every row's first **two** choices in the remaining order, stopping
  at its own label if earlier, belong to V ∪ L.
* |L| ≤ |V|. The labels in L need not win.
* V is the **entire optimum of a single projection** of M without H.
  Each of its members already wins on some projection of at most
  two rows.

This last distinction matters. The [all-pairs algorithm](../projections/TABLE_ROUTE.md)
reports a union. To [restore the deleted outsiders](../entropy/DECISION_PRICE.md#cheap-rows-at-any-chosen-basis)
cheaply we want one projection whose rank is exactly our output size.

## The last second choice

Let F(S) be the free winners after deleting H and contracting B − S,
for S a set of rows. It has size |S| and grows by inclusion when S
grows, by greedy prefix closure. In particular the first choice of b
is the unique member of F({b}).

Get first choices by a batch of set minima. For each row choosing
an outsider get its second choice by another batch, excluding the
first. Group the rows by their first choice w. Take one representative
per group. For an outsider w, choose the row a with the **most
expensive second choice** and put that second choice in L. A group
choosing a basis label consists only of that row.

Write W for the distinct first choices and A for the representatives.
Then F(A) = W by inclusion and counting. Consider any nonrepresentative
b with second choice z strictly cheaper than its representative's.
We claim

    F({a,b}) = {w,z}.

In this rank-two projection every earlier available label other
than w is a loop, since it misses both rows. The label z touches b
but misses a. It is therefore parallel to b. The first choice w
touches a, so w remains a nonloop after contracting b. Thus w and
z are independent and both win. This works for abstract matroids,
including z = b. An equal second choice is already in L.

Consequently F(A+b) = W ∪ {z} whenever such a z is outside W.
Take one such b per distinct new z, forming I. Inclusion followed
by counting gives

    F(A ∪ I) = W ∪ {all those new z} = V.

This needs no further comparisons or projection solves. In
particular |L| ≤ |W| ≤ |V|. The representative rule differs from
[heaviest-row pivoting](../repair/PREFIX_REPAIR.md), which controls deficits
of prefixes.

## Consequence for the record prior

Use [decision price](../entropy/DECISION_PRICE.md) notation. After C expected
comparisons select any basis, polarity and initial suspension of
h₀ outsiders. Write g_d for the number of basis rows with at most d
cheaper unsuspended competitors. Set q = ⌊d/2⌋. Then

    E g_d ≤ 2 · 71^q (35 E h₀ + 2(C + K(d+1)n)/R).

Here K is an absolute constant, enlarged if necessary. The earlier
factor was 36^d. The improvement is exponential in d.

Run rounds 0 through q on the **original** rows. After each, add all
outsiders in V ∪ L to H. Each row either already sees its own label
among its first two choices or loses two cheaper competitors. Hence
at round q all g_d rows have their own label in V ∪ L. Write vᵢ
for the size of V in round i and z = max(0, maxᵢ(vᵢ − 35hᵢ)).
Then

    hᵢ₊₁ ≤ hᵢ + 2vᵢ,
    35hᵢ₊₁ + z ≤ 71(35hᵢ + z),
    g_d ≤ 2v_q ≤ 2 · 71^q (35h₀ + z).

Take the best positive round if one exists. Contract the other
rows, restore H and retain only V ∪ H. Earlier rejections still
lose after restoration. Every winner of this projected solve wins
globally. The dual has rank hᵢ, so the same rate 1/18 sample and
filter as in decision price gives R E z ≤ 2(C + K(d+1)n).
In fact the proof of that inequality charges the sample at most
9R(vᵢ+hᵢ)/18 and loses at most 18hᵢ labels in expectation.

One can substitute 2 · 71^⌊d/2⌋ for 36^d throughout the
[reverse-run packing bound](../prices/REVERSE_PRICES.md#what-a-hard-prior-would-have-to-contain).
In particular, for fixed k the lower bound on the fraction covered
by disjoint stars improves accordingly. The [tree obstruction](PROJECTION_TREE.md)
shows why extending the number of choices by merely allowing all
constant-size projections is difficult.

[Lean](../../LinearMatroid/SecondChoice.lean) verifies the rank-two
pivot, persistence under additional releases with earlier loops,
and the round arithmetic. Inclusion, counting, the algorithm and
the record-prior assembly are written arguments. The [checker](../../scripts/check_second_choice.py)
compares the projection and restoration identities to binary
greedy in 20,000 seeded trials.
