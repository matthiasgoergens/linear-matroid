# Change the common basis before testing

[Restoring deleted labels](RESTORE_TEST.md) lets us set matched pairs
aside without a common basis. For two surviving matchings, any large
loss requires many paths through bad pairs alone.

In the [pair problem](PAIR_BUDGET.md) we want O(k) unmatched pairs
after removing k labels from two reversed exchange graphs. Three
ways to spend a rank budget are [common orders](DOT_LAYERS.md),
[consecutive swaps](ADJACENT_BUDGET.md) and [triangular tests](TRIANGULAR_TEST.md).

**Even mixing these tests can require Ω(log n) tests** on a binary
matroid with two genuine optima and both surviving graphs perfect
matchings. Here we keep the two original bases for triangular tests
and the original constraints for the two order tests. The lower bound
also holds for fractional covers. On the same instances **three tests
suffice** after changing the common basis. This suggests a new choice
to optimise before spending a rank budget.

## When can we change basis?

Use the [triangular setup](TRIANGULAR_TEST.md). There are s surviving
pairs (bᵢ,yᵢ) on U. Both A and B have basis Y of all y labels, and
A has basis X of all b labels. Let w = r_M(U) − s ≤ t ≤ k.
Columns are the components of the reversed H graph on U. We call
a pair bad if it crosses columns. Write X_J and Y_J for the two
halves of a set of indices J, and I for the complementary indices.

Suppose the following hold.

1. The pairs of J together form a union of whole columns. Choose J
   disjoint from the bad pairs we want to test.
2. In B after contracting Y_I and restricting to the J pairs, the
   P optimum is X_J.

Then we can use **X_J ∪ Y_I** as a common basis. In particular one
can simultaneously switch every good pair forming a two-element
column. Each such local problem is a parallel pair and the
[zero crossing theorem](IMPROVING_CUTS.md) combines their answers.

In B the basis assertion follows from condition 2. In A contract X_J,
delete Y_J and keep both labels of each remaining pair. The supports
at X_I are induced, so the original triangular argument gives basis
Y_I. Moreover at the mixed basis the support of bᵢ for i in I,
restricted to Y_I, contains yᵢ and otherwise only ancestors of i
in the **induced** graph on I with arcs j → i for off-diagonal
A exchanges bⱼ → yᵢ at X. Paths through J disappear.

What happens in B? Every support edge yⱼ → bᵢ between different
remaining columns still goes forward in P. To see this, take the old
support of bᵢ. Any y in Y_J in it precedes bᵢ by condition 1.
In the contracted local problem of condition 2, y is spanned by a
set L of earlier X_J labels. In the original B, let E be the union
of their old Y supports restricted to Y_I. Each label in E precedes
the corresponding member of L by condition 1. We claim y is spanned
by L ∪ E. Indeed L ∪ E is independent as L is independent over Y_I.
Adding Y_I − E to L ∪ E increases rank by its full size. The same
increase holds over L ∪ E + y since the latter set is spanned by
Y_J ∪ E, a subset of the old basis disjoint from Y_I − E. Thus the
spanning assertion after contracting Y_I already holds with E.
Substitute these spans into the support of bᵢ. All new external
labels precede bᵢ, as claimed.

### A sufficient condition with no degree bound

Suppose every directed path i → ... → j in the induced A graph on
I satisfies P(bᵢ) < P(yⱼ). Single arcs satisfy this automatically.
This condition holds, for example, when switching the isolated
good pairs leaves no path of length two.

Assign index j the largest P(bᵢ) over its ancestors including itself.
This number lies in [P(bⱼ), P(yⱼ)) and is nondecreasing on arcs.
Break ties topologically. Colour columns independently red or blue
and select bad pairs with b red and y blue. Every off-diagonal
support arc in A on these indices goes forward in the assigned order.
In B all selected supports cross columns, so each goes from a y
earlier in P than the target b. Thus it too goes forward and there
is no diagonal. The [triangular bound](TRIANGULAR_TEST.md) limits
each selection to w, with the **same** budget since only the basis
changed. Each bad pair survives with probability 1/4. Consequently
if J avoids all bad pairs the loss is at most t + 4w ≤ 5k.

## An obstruction for the original tests

We specify a family with n main indices at height h, where

    2n = (h+2) 2^h.

Each index represents a pair bᵢ,yᵢ. The following recursion prescribes
two relations C and D on main indices. C includes the diagonal and D
does not. It also specifies a list of groups in P order and a Q list
of opening y and closing b events.

* Start with one singleton group, one opening and one closing.
* At height h+1 take two copies L,R of height h and a group T of
  2^h new indices. List the groups in order R,T,L in P. In Q open
  all T, run L then R and close all T. Within T open in decreasing
  index order and close in increasing order.
* Preserve both relations inside each copy. Add all L → R to C and
  all R → T and T → L to D. Include the new diagonal in C.

Hence every off-diagonal C arc goes from a Q interval ending before
the next opens. Each D arc goes between overlapping Q intervals in
strictly increasing P group order.

We will realise these exact supports at Y in A and B on the main
rows and columns. Every triangular test at Y has to order the selected
indices consistently with both relations. It cannot meet all three
parts because L → R → T → L is a directed triangle. Inductively
it takes at most 2^h main indices at height h, since at the next
step it takes at most two parts of capacity 2^h each. At X both
minors will have the main diagonal, so no main pair passes the
differing-entry test there.

Within each group we also force the b labels to increase and the y
labels to decrease in **both** order constraints. Thus common orders
and consecutive blocks each take at most one main index per group.
There are 2^(h+1)−1 groups. Counting covered indices, any mixture
of the three tests requires total weight at least (h+2)/4.

[Lean](../../LinearMatroid/MixedTests.lean) proves the recursive capacities
from the two relations and the one-per-group condition, and the
integral cover bound. The fractional version follows by summing
weighted capacities. The realisation and pivot theorem are written
proofs.

## Binary realisation

All matrices below are binary, with rows indexed by the named basis.
Use the block completion from [opposed chains](ADJACENT_BUDGET.md#opposed-chains-in-a-binary-matroid).
For each main index include four G,H pairs

    (b,y)   (a,r)   (l,d)   (u,t).

For each gap i,j between consecutive indices of one group include
two more pairs (c,z), (v,w) specific to that gap. Write s for the
total number of pairs. Use these two ordinary exchange matrices.

* At G take A₀ with the paired diagonal, uᵢ → yᵢ, and bᵢ → tⱼ
  according to the ones of W = C⁻¹ + I. For each gap add bᵢ → z
  and v → yᵢ.
* At H take B₀ with yᵢ → aᵢ, rᵢ → lᵢ, dᵢ → bᵢ, tᵢ → uᵢ,
  dᵢ → aᵢ, and yᵢ → bⱼ according to D. For each gap add z → c,
  w → v, z → bⱼ and yⱼ → v.

The inverse of C exists by triangularity, and W still goes strictly
left to right between disjoint Q intervals by transitivity. In A₀
the c rows and w columns are unit vectors, so the z columns and v
rows do not affect the main inverse block. On b,u rows and y,t
columns we have

    [ I W ]
    [ I I ].

The Schur complement of the lower I is I+W = C⁻¹, giving exactly C
in the main block of A₀⁻¹. In B₀ the main block is D. To see that
B₀ is invertible and its inverse has the main diagonal, ignore the
unit c columns and w rows with their matched z rows and v columns.
On y,d rows and b,a columns the matrix is

    [ D I ]
    [ I I ].

The main inverse block is (I+D)⁻¹ with diagonal one by P group order.
The other pairs give independent units. Complete the two ordinary
matrices using H as coordinate basis and the following G columns,
adding s extras on each side.

    [ B₀          I ]
    [ A₀⁻¹ + B₀   I ]

Put the extra G elements first and extra H last in P, and vice versa
in Q. Use these ordinary orders, where letters denote whole families.

* P starts c,u,l. Process the groups in P order, each with increasing
  b, then all its d, then all its a, then decreasing y. Finish w,t,r.
* Q starts w,d,r,l. Use the recursive event list, inserting tᵢ,uᵢ
  immediately before each yᵢ. Finish a,c.
* In both lists insert z after bᵢ and v after yⱼ for each gap i,j.

All A₀ edges respect P, and all B₀ edges respect Q. These facts and
the extra labels certify genuine optimality. Removing the extras
leaves exactly the paired diagonal reversed at G. At H it leaves
the matching y → a, r → l, d → b, t → u, z → c, w → v.
In particular every main pair is bad. The gap paths bᵢ → z → bⱼ
and yⱼ → v → yᵢ are common constraints as required.

Now change just the t labels to u in the common basis. In B these
are parallel replacements. In A the t columns of A₀ are replaced by
the unit u columns. The main inverse block becomes I. Thus **one**
triangular test takes every main pair in P group order. The remaining
bad pairs (a,r) and (l,d) each take one more test since their
respective square blocks are identity in A and zero in B.

[The checker](../../experiments/mixed_tests.py) verifies the full binary
completion, both orders, the support blocks and the mixed basis for
heights zero through six. Here k = 2s, so these instances isolate a
limitation of fixed test covers. They give no superlinear lower bound
on matching loss or on optimisation comparisons.
