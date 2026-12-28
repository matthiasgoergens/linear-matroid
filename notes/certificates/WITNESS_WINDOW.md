# Which columns can a witness use?

[Keeping the witnesses together](MARKED_WITNESS.md) uses a shared
random sample and short lists. The first witness must be compatible
with the second, and each outsider pays at most once.

The [two-list algorithm](WITNESS_CUT.md) uses two witnesses x,z for
each charged outsider y. The second witness limits which rank squares
can justify the first. This gives smaller public lists at the same
comparison cost. There are unions of two binary bases where the old
benchmark gives zero progress and the new one recovers a linear score.

## Constructing the lists

As before, P is a comparison transcript, p a guessed extension with
minimum basis H and q the true extension with minimum basis G. Use
cheap-first orders. Let F be the transitive closure of P and all arcs
x → y with x in H, y outside H and H−x+y a basis. Every F extension
gives H. For each row z in H choose **any** public linear extension
b_z of F. They need not agree.

For an outsider y admit a pair of rows (x,z) if z precedes y in F
and x,y have a [possible exchange](../exchanges/SWAP_COMPONENTS.md) at a P-ideal U
satisfying the extra condition

    every v in U equal to z or following z in F precedes y in b_z.   (1)

In particular U must make x,y simultaneously available, with each
raising rank by one and the pair raising it by only one. All tests
use the public data. Project the admitted pairs onto the first and
second coordinates to make the two lists at y. As before, the hidden
active lists Aᵧ,Bᵧ retain only labels dearer than y in q.

**Theorem.** For every S ⊆ H the mistakes S − G inject into distinct
outsiders y. Each assigned pair x → y has x in Aᵧ and the latest
F-predecessor z of y from S in true order belongs to Bᵧ. In fact
(x,z) is admitted and q(y) < q(x) ≤ q(z) in position notation.

**Proof.** Give each label v the score s(v) of the latest true
position among weak F predecessors of v in S, counting from one,
or zero if none. On positive scores let a(v) be that latest row.
Order the labels by increasing score. On each positive tie use b_z
where z is the unique row at that position. Break zero ties with
any one F extension. The resulting order t respects F since scores
are monotone along F and all tie orders respect F.

Use the [red injection](../exchanges/EXCHANGE_SATURATION.md#two-legal-squares)
for t,q. For a mistake x its assigned outsider y comes later in t
and earlier in q. The legal square uses exactly

    U = {v : v before y in t and before x in q}.

Now s(y) ≥ s(x) ≥ the true position of x, so z = a(y) exists and
is at least as dear as x. Every weak F successor v of z in U has
s(v) ≥ s(z) = s(y). As v precedes y in t, equality holds. Their
tie was resolved by b_z, proving (1). The algorithm never computes t.

## Consequence for comparisons

Use the projected lists in the [bipartite cover](WITNESS_CUT.md).
For integer k ≥ 1 put

    K' = min over L,R ⊆ H of
         |L| + |R| + k · #{y : Aᵧ − L and Bᵧ − R are both nonempty}.

The theorem applies simultaneously to every possible retained set
H − (L ∪ R). Thus paying for both copies of y still bounds the number
of mistakes. For fixed k and ε > 0 we obtain W ⊆ H and a certified
upper bound d on |W − G| in expected O(n) comparisons with

    E[|W| − k d] ≥ |H| − K' − εn.

Both lists only shrink, so K' ≤ K for **every** choice of the orders.
Projection loses some information since two retained entries might
come from different pairs. Enumerating the public ideals may be
exponential. The [sufficient preparation](WITNESS_CUT.md#the-obstruction-is-a-packing)
for arbitrary matroids now only needs a linear expected gap below
rank for K' at k = 96. We do not yet have such a preparation in general.

## A single late column changes the bound

For integer a ≥ 1 take the binary coordinate basis H of rank 8a+1.
Partition the rows into E₁,E₂ of size 3a each, D₁,D₂ of size a each
and one row h. Add the following outsiders.

* uᵢ is the sum of Eᵢ for i = 1,2.
* For each g in Dᵢ, z_g is a parallel copy of g.
* c is the sum of **all** rows.
* Add a copy of every e row except the first in each Eᵢ.

These form another basis. The copies and the two sums recover both
E groups and both D groups, leaving c to recover h. Let P require
only uᵢ before every z_g for g in Dᵢ. Guess H first. Use true order

    u₁,u₂ → all z → both E groups → c → remaining copies → both D groups → h

where the separators indicate successive blocks. Within the E groups
use index order. Exactly the last row of each E group loses there.
Use a common b_z with H first, then u₁,u₂, all z, remaining copies
and finally c.

**Old K equals rank for k ≥ 4.** Recall the packing interpretation.
Each z_g for g in Dᵢ can take three first rows from the opposite E
group and three last rows from Eᵢ. Indeed every opposite e can
exchange with z_g. Contract c, all rows except e,g and also uᵢ.
This is legal, uᵢ is redundant, and the remaining equation identifies
e and g as parallel nonloops. For the second list all of Eᵢ precedes
z_g in F via uᵢ. Both comparisons reverse. Partition each E group
into triples to use every row once per role. At z_g also pack g
in both roles, using the parallel pair after uᵢ. Finally pack h in
both roles at c by contracting all other rows. This fills all row
capacity on each side.

**New K' ≤ 2a+1+2k.** The only row ancestors of z_g in F are g
and Eᵢ. Every one of them precedes c in F. Since c is last in the
tie orders, (1) forbids c in every square at z_g. Without c the
coordinate g occurs only on g and z_g. A prefix containing g leaves
z_g a loop, and otherwise no e can exchange with it. So every E
row disappears from the first list at every z_g.

Erase just the 2a+1 non-E rows on the first side. The only remaining
active hits there are at u₁,u₂ since c and the remaining copies are
dearer than all E rows. This gives the claimed cost. Taking W equal
to both E groups certifies two errors on 6a rows, which is tight.
The optimised score guarantee before the εn loss is at least 6a−2k.

This separates the two benchmarks. On this family a fixed red order
with c last also works. The general gain of the theorem is that the
public restriction survives the target-dependent reordering used by
the two-list algorithm.

## Verification

[Lean](../../LinearMatroid/WitnessWindow.lean) constructs the refined order,
proves the injection with (1) and derives the cover score inequality.
It assumes basis preservation under F, bounded public tie orders and
the defining properties of the maximum scores. The comparison cost
and the family are written arguments. [Finite checks](../../scripts/check_witness_window.py)
enumerate the legal squares independently and check every target subset
on 2,000 small binary inputs, plus the family at four sizes.
