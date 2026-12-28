# Moving the basis between adjacent swaps

How many canonical pairs can a small deletion disconnect? We give
a test inside a **single row**, even when the whole row is one
strong component in the [local batch method](LOCAL_BATCHES.md).
A moving basis determines two sets per dot. An ordinary graph colouring
then bounds how many dots can actually be broken. Long chains of
basis changes can cancel, even over the binary field.

## Result

Take two orders P,Q with greedy bases differing by d elements on
each side. Delete k labels from their reversed exchange graphs and
seek inversions connected in both remaining graphs. Use the
[common second basis reduction](ROW_WINDOW.md#a-common-second-basis)
after contracting common winners and deleting common losers. In this
reduced matroid M we put aside Z' = I ⊔ J, with t ≤ k labels per
side. On U = X ⊔ Y the two minors A and B fix the set aside according
to the two bases, contracting I and J respectively. Put n = d−t.

In A the P basis is X and the Q basis is Y. In B the Q basis is Y.
At X in A, reversed exchanges stay within the original surviving
rows. At Y in B they stay within the original surviving columns.
Use [canonical dots](DOT_CELLS.md) in A, listing the pairs xᵢ,yᵢ
in increasing P order of xᵢ. Each is an inversion within a row.
A dot is bad if it crosses columns.

Build the graph below on the bad dots. If its fractional chromatic
number is c, then the number of bad dots is at most

    c λ,      λ = r_M(Z') + r_M(U) − r_M(M) ≤ 2t.

Here r_M(M) denotes the full rank. Thus **at least d−t−cλ pairs**
survive, without rematching. The same inequality applies to any
subset of the bad dots with its own colouring. One can also colour
all dots before checking columns. In particular the maximum size
of an independent set of bad dots is at most λ.

## The moving basis

Just before pair i use the following basis of A.

    Eᵢ = {xⱼ : j < i} ∪ {yⱼ : j ≥ i}.

To see this, contract the earlier X and scan Y in Q order. Starting
with no contractions every y wins. Each additional contraction of
xⱼ removes exactly yⱼ. Indeed the marginal of xⱼ over earlier X
and the growing Y prefix drops precisely there by the dot definition.
The full P and Q prefixes in that definition have the same spans as
their respective winning subsets. Taking the difference of marginals
on the rank square shows that exactly this y switches from win to
loss. This proves the basis formula by induction.

Let Cᵢ be the fundamental support of xᵢ at Eᵢ. It includes yᵢ,
since replacing yᵢ by xᵢ gives the next basis. All other Y elements
of Cᵢ are earlier in Q than yᵢ, since xᵢ is spanned as soon as the
scan accepts yᵢ. Write Fᵢ for the flat spanned by Eᵢ minus yᵢ.
This hyperplane excludes xᵢ and yᵢ. Let Pᵢ be the strict P prefix
before xᵢ on U. Define

    lowᵢ  = Pᵢ ∪ ((Cᵢ ∩ Y) − {yᵢ}),
    highᵢ = Pᵢ ∪ (Fᵢ ∩ Y).

The whole prefix Pᵢ is spanned by the earlier X, so lowᵢ ⊆ highᵢ
and highᵢ lies in Fᵢ. For i < j put an undirected conflict edge
exactly when

    lowᵢ ∪ {xᵢ,yᵢ} ⊄ highⱼ.

Equivalently some Y label in Cᵢ is outside Fⱼ. Its index must lie
between i and j inclusive. The test uses only ranks and the two orders.

## Why pairwise compatibility suffices

Test an independent set of bad dots in index order. At i let T
be lowᵢ together with all labels already scanned. Insert the missing
members of lowᵢ and then scan xᵢ,yᵢ consecutively. Every earlier
step inserted only its low set and two endpoints. Thus

    lowᵢ ⊆ T ⊆ highᵢ.

In A, xᵢ wins over T because the hyperplane excludes it. It loses
over T+yᵢ since the full support is present. In B its bit is the
same either way. To see this, T consists of Pᵢ with some extra Y
labels. For each X label in T or equal to xᵢ, every Y support
member in B outside T is in the same column as that X label.
Otherwise the exchange would be forward in P and the Y label
would already be in Pᵢ. After contracting Y ∩ T, these supports
therefore separate by columns. Restrict to the remaining Y basis
and the X labels in question. This is a direct sum across columns,
so adding yᵢ cannot affect the bit of xᵢ.

The [adjacent swap lemma](ADJACENT_BUDGET.md) now charges one unit
of λ for each test. Explicitly, r_M(T ∪ Z') − r_M(T) is nonincreasing
and must drop over the pair. Otherwise all four edges of the rank
square have identical increments under both fixings. This contradicts
the two bit tests. Summing the bound on independent sets against
any fractional colouring proves the result.

### What reachability misses

Draw i → j when j > i and yⱼ belongs to Cᵢ. These arrows go forward
in P index and strictly backwards in the Q order of partners.
Every conflict i,j implies a path i → … → j. Indeed if yₖ is outside
Fⱼ with k < j, the circuit of xₖ expresses yₖ using X through k
and the Y children of k. All those X are inside Fⱼ, so some child
is still outside. This must end at j, as all later Y are inside.
Start with the witness in Cᵢ. Consequently every antichain of this
reachability order is a legal test. The hyperplanes can do more.

## A connected binary example

Use h ≥ 3 groups of two indices each, starting at group zero.
In Y coordinates take each x in group g to equal its own y plus
both Y labels of the next group, omitting the latter at the end.
Call the matrix C. It is its own inverse since the two paths over
each two-group jump cancel over GF(2).

In P list X groups in increasing order, placing each Y group just
after the **next** X group and appending the last Y group at the end.
In Q list Y groups in decreasing order, placing each X group just
after the **next listed** Y group and appending X group zero at the
end. Use increasing coordinate inside each group. The inverse formula
certifies X in P and the original formula certifies Y in Q. At X
every diagonal and every next-group exchange reverses, so the row
is connected. Both orders have an unbounded number of runs.

The moving basis pivots each x against its own y. Its support uses
exactly that y and both next-group Y labels when available. Thus
every earlier group reaches every later group. But yₖ falls outside
the hyperplane at j only for k = j or k in the immediately preceding
group. Indeed in the latter group its expansion in the moving basis
uses both current Y coordinates, substituting an already pivoted
coordinate if needed. From two or more groups back the two copies
cancel. Hence the conflict graph joins exactly groups at distance
one or two, and three colours suffice.

For a concrete deletion choose the first coordinate of every third
group starting at zero. In B zero these columns of C to obtain D.
Exactly the chosen dots are bad, since their X labels are isolated
and all other diagonal exchanges survive. They form one legal test,
although reachability would separate every two of them.

To realise both minors in one matroid write C+D = EF with E the
chosen columns of C and F the corresponding coordinate selector.
Adjoin one exceptional pair per chosen coordinate, use Y and the
exceptional Y as the unit basis, and use the following columns for
X and the exceptional X.

    [ D   E ]
    [ F   I ]

The Schur complement is C. Put exceptional X first and exceptional
Y last in P, reversing those placements in Q. The inverse ordinary
block is C⁻¹, so both full bases are optimal and the two contractions
give A and B. This separates two ways of scheduling the tests.
The example itself has an easy direct matching bound.

## Checks and scope

[Lean](../../LinearMatroid/PivotWindows.lean) proves the unchanged B bit
from the support cut, the switch for every intermediate prefix,
assembly from pairwise compatibility and the λ bound. It takes the
rank, support and inclusion certificates as inputs. The construction
of these certificates from dots, colouring and example are written
proofs. Run `python3 -B experiments/pivot_windows.py` for binary
checks including every invertible three-dimensional matrix and every
order within the two basis lists, random instances and the cancellation
family.

The graph can have large chromatic number. In particular, bounding
the canonical errors alone cannot settle robust matching, as
[restarting](RESTART.md) can change many partners at once. No
comparison algorithm is assumed to know P and Q.
