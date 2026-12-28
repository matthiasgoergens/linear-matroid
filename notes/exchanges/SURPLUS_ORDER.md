# Reorder a surplus test using three exchange graphs

[Count the other candidates too](WINDOW_SAMPLE.md) gives a linear
matching loss in the rank charges of arbitrary split leaves. Dense
cross-column exchanges can cost one even with unbounded cover size.

In [the candidate test](SURPLUS_TEST.md), many late labels can win
only because the proof preserved unnecessary comparisons. We can
choose an order by looking for cycles. This also gives a test on a
single basis exchange of arbitrary size, without a mark assumption.

Use the same A,B,R,X,Y, orders P,Q and row and column partitions.
The two ranks in A and B are n, with r(R) = n+w. Take T ⊆ X and
U ⊆ Y of equal size such that

* H = C ∪ U is a basis of A where C = X − T,
* in A/C on T ∪ U, every fundamental exchange at T stays in one row.

For the [surplus split](SURPLUS_TEST.md#three-parts-of-the-matching),
C = E ∪ W. H is a basis by replacing F with E ∪ U in F ∪ W.
All T follow all U in Q, giving the row condition. We want to
match T to U by inversions inside row-column intersections.

## The graph

Use the following arcs, with exchanges directed from a basis
member to its possible replacement.

1. In A at X retain exchanges into U.
2. In A at H retain exchanges into Y − U.
3. In B at Y retain exchanges across columns.
4. Put u → t whenever u ∈ U and t ∈ T share both parts but
   t,u are **not** an allowed inversion in the original orders.

**Theorem.** If deleting s vertices makes this graph acyclic,
at most 4w + 3s members of T go unmatched. In the surplus split
this replaces the term 4w + 2ℓ, leaving the subsequent run charges
unchanged. No element needs to be removed from the actual matching.

In fact use any order O respecting rule 4. Let

* p count X misses in greedy A on X ∪ U under O,
* q count H misses in greedy A on H ∪ Y under O,
* D ⊆ C meet every backward arc of rule 3 at its X endpoint.

Then the loss is at most **4w + 3p + 2q + 2|D|**. This version
requires all backward arcs of rule 3 to end in C. One may restrict
rule 4 to a particular Hall obstruction when bounding its deficiency.

To obtain the graph version, let S be the removed vertices.
Place S ∩ C first, then S ∩ U, then S ∩ (Y − U), then the topological
order on the rest, and finally S ∩ T. This respects rule 4. Set
D = S ∩ C. Backward arcs of rule 1 are covered by S ∩ (U ∪ T),
and those of rule 2 by S ∩ (Y − U). The [improving cut bound](IMPROVING_CUTS.md)
on singleton blocks gives p and q at most the respective cover
sizes. These two covers and D are disjoint.

## Why the reordered test works

Fix a Hall obstruction I ⊆ T, J ⊆ U with no allowed pair across it.
For V ⊆ I compare two scans in O.

* In A on K = H ∪ V force C to win by contracting it. Predict
  membership of U inside rows. This is exact by the direct sum
  at T, restricted to U ∪ V.
* In B take K ∪ Y, omitting D. Predict membership of U inside
  columns. This is exact at Y by rule 3 after the omissions.

With V empty, all U win in the first scan. With V = I at least
|I|−p members of I win there. Indeed restricting X ∪ U to K
preserves the X winners that remain. At most p members of C ∪ I
are missing, and forcing C displaces at most the number missing
in C. Thus at least |I|+|J|−|U|−p members of J switch from wins
to losses.

For any V the two predictions disagree on at most p + q + 2w + |D|
members of U. To see this, undo the forcing of C, affecting at most
p U decisions. Insert Y − U in A. At most q inserted labels win
since removing V preserves their wins and leaves H ∪ Y. The old
rank was full so at most q old winners are displaced. Change from
A to B on this same set, affecting at most 2w decisions by containment
in R. Finally omit D. This can only add winners among U and adds
at most |D| since Y remains.

Choose V by retaining the red rows of I for independent fair row
colours. Each switching u in J loses exactly when its row is red.
The second bit does not depend on that row coin since every I
candidate in its cell follows u under rule 4. Thus half the
switches contribute in expectation. Doubling the disagreement cap
and adding p gives the asserted loss by Hall.

[Lean](../../LinearMatroid/SurplusOrder.lean) checks the effects of
forcing and omitting labels, the combined disagreement estimate
and the coin and deficiency calculation from local test hypotheses.
The reduction to those tests, the graph criterion and examples are
written proofs.

## Eliminating an unbounded late-label charge

Use binary coordinates u,v,y per block, with X labels

    b = u,     r = y+u,     t = y+v.

Take P in blocks r,b,y,t,u,v. In Q put all u,v before the mark,
then all y, then all X of these blocks. Here W contains r, T
contains b,t and U contains u,v. The B columns on a block are
{r,b,y,u} and {t,v}. Keeping P on X ∪ F forces y before t
by the cross-column exchange. In the old baseline scan without
b,t, y wins since it precedes u. This costs one per block even
after delaying y as far as permitted.

Instead take O in blocks r,b,u,y,t,v. The X supports of u,v are
{b} and {r,b,t}, the H support of y is {r,u}, and y precedes t.
The reordered graph is acyclic. The bound has no late-label term.

## Cycles are real even in auxiliary rank one

For a different binary block take coordinates a,b,c,d,e. Write the
five X labels as

    x₀ = b+c+d+e,  x₁ = a+b+c,  x₂ = c+d+e,
    x₃ = d,        x₄ = a+b+d.

Use P in blocks x₃,x₁,x₄,d,c,x₂,e,x₀,b,a. In Q put a,b,d,e of
every block before the mark, then all c, then all block X.
Here W contains x₁, U contains a,b,d,e. The B columns separate
{x₂,e} from the rest. There is a cycle

    x₀ → a → c → x₂ → e → x₀.

Indeed a = x₀+x₂+x₃+x₄ and e = x₁+x₂+x₄ give the two rule 1
arcs. At H, c = x₁+a+b gives rule 2. The remaining arcs cross
columns at Y. Disjoint copies force one deletion each, even
without rule 4. Yet perfect pairs exist via x₀,a and x₂,e and
x₃,d and x₁,c and x₄,b, as is seen from the supports and orders.

For either construction, realise the mark by adjoining independent
coordinates h,s, and labels m = s+h and g = h+f, with f the first
early Y coordinate of the first block. Prepend h to P and append
m,s,g. Prepend g to Q and put s,m at the mark position in that
order. Remove h,g, contracting h in A and g in B. The blocks
retain the displayed supports, m is the unique mark, and m,s
pair with each other. In the first example append m,s in O.
These examples separate tests in the chosen orientation. They
do not give a lower bound on matching loss.
