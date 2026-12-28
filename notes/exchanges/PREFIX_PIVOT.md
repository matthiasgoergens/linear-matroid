# Match the prefix and keep its surplus

[Vary the candidates](SURPLUS_TEST.md) bypasses an unbounded
contraction cost. In auxiliary rank one at most four further pairs
are lost if all Y precede the mark, regardless of dependency depth.

[Parallel promotion](PARALLEL_SPAN.md) charges a mark for the depth
of its prerequisites. Here we can eliminate a long chain even when
every prerequisite really is needed by that schedule. The price is
a rank measuring how far we must change one contraction to keep
column predictions local.

Use the [common basis reduction](RESTART.md#the-objects-used-in-the-test).
A takes X under P and Y under Q. B takes Y under Q. Each shore has
size n ≥ d−k. R dominates both scans and has rank n+w, with w ≤ k.
Mark the X winners in R under Q. Suppose w > 0. Write E,F for the X,Y
labels strictly before the first mark.

On E ∪ F all three ranks agree. Indeed R and each other rank agree
on that prefix, so their nondecreasing difference vanishes throughout.
Scan just the prefix in P order. All E win by restriction. Write
E ∪ U for the winners and Z = F − U. Thus |Z| = |E| and U is the
surplus of Y over X there.

## Choose a contraction

Keep the labels outside E ∪ Z. In A contract E, deleting Z.
In B choose any basis C of the prefix **modulo U**, disjoint from U.
Contract C and delete the remaining labels of E ∪ Z. The resulting
B basis is Y − Z since C ∪ U spans exactly the same flat as F.
Require that at this basis every exchange y → x between different
old columns has y before x in P. Put

    c = r_B(E ∪ C) − |E|.

* C = Z always works since it induces the old B graph. Its cost
  is at most min(|E|, |U|).
* C = E costs zero. A sufficient condition is that each z in Z
  uses only U labels in its own column in its support at E ∪ U.
  Indeed replace each z in the original support of x by its new
  support. If z precedes x in P, all its replacements precede x
  too, by prefix greedy. Otherwise z shares the column of x.
  After contracting E this proves the required condition.
* In particular C = E works if every e in E has its original
  B support inside its own column. The prefix is then a direct
  sum by columns, witnessed at F, and stays so at E ∪ U.

**Theorem.** In auxiliary rank one we can match at least

    n − 4(1+c)

inversions inside the surviving row-column intersections. This
holds for arbitrary prefix imbalance, runs and dependency depth.
More generally subtract from n the following cost, where j(x)
counts Y runs strictly after the first mark and before x in Q.

    4(w+c) + 4 Σ_{marks x after the first} j(x)

One can choose the best admissible C. This is a structural result
for two orders, without a claim that C is known to the optimisation
algorithm.

## Why the two pieces fit

**Match E to Z.** Use the dots of P,Q restricted to the prefix.
The winners common to both orders are U. All other dots give
distinct inversions from E to Z. The B basis F has the original
supports for E since all their members precede the E endpoint in
Q. The [dot theorem](DOT_CELLS.md) therefore gives the columns.

For rows, take the union D of the strict restricted P prefix at e
and strict Q prefix at z in the dot test. For any member of D or
z, each external-row member of its support at the original A basis
X precedes it in both orders. In particular that member is in the
prefix, and in D. Contract X ∩ D. The surviving supports of D and z
are now within rows. Restricting to them and the remaining basis
gives a direct sum by rows. Contracting the rest of D leaves e,z
parallel nonloops by the dot test, so they share a row. This is
the [support cut argument](RESTART.md#why-the-new-pairs-respect-both-old-graphs).
It matters here because the restricted P basis has changed.

**Promote U in one batch.** On the remaining labels A/E takes
X − E in P and Y − Z in Q. The latter follows by replacing F by
E ∪ U and contracting E. At X − E the A exchanges are induced.
Every A exchange into U stays in its row because every remaining X
is later in Q. In B/C the cross-column constraints hold in P by
the choice of C and survive any promotion of U.

Take a Hall obstruction D,S on the remaining X,Y labels, meaning
that there is no allowed pair from D to S. Promote S ∩ U first,
then the rest of U, always leaving the unpromoted labels in P order.
Among D labels lost in A during the first step, each has a bit
determined by its own row coin when testing promotion of just the
red rows. Its B bit is independent of that coin. Indeed any batch
member sharing both parts already precedes it in P, since it
precedes it in Q. Both claims use the [zero crossing theorem](IMPROVING_CUTS.md).

For every test order A/E and B/E disagree on at most 2w labels,
by containment in R/E and the full rank gaps. Changing B/E to B/C
adds at most 2c disagreements. Both scans contain the winners
after contracting E ∪ C, and each loses at most c to that larger
contraction by telescoping ranks. Consequently at most 4(w+c)
members of D are lost in the first step by averaging over colours.

**Resume Q.** Once all U have moved, the contracted prefix spans
F in both matroids, regardless of C. Later tests can use the actual
Q prefix in the original A,B. In particular, restoring Z there and
putting E back in Q order does not change any later decisions.
The first mark itself loses in A and B and can enter the prefix
for free. Apply the [run argument](BATCH_SPAN.md#test-an-independent-set)
to the remaining runs. Each costs at most four times the number of
marks still to come. In rank one all subsequent scans agree after
the prefix. Promotions outside S cost at most one D label each
throughout. Every remaining X eventually loses. Hall's inequality
with the stated slack follows, and the prefix matching is disjoint.

## A binary example

Take coordinates h, s and uᵢ,zᵢ for 1 ≤ i ≤ m. Use Y consisting of
s and all uᵢ,zᵢ, and X consisting of a and all vᵢ,xᵢ. With x₀ the
zero vector, define

    vᵢ = uᵢ,       xᵢ = xᵢ₋₁ + uᵢ + zᵢ,
    a = s + xₘ + h,       g = h + z₁.

Use distinct labels even for parallel vectors. Take

    P = h, (xᵢ, vᵢ, uᵢ, zᵢ) in increasing i, a, s, g
    Q = g, (uᵢ, zᵢ, xᵢ) in increasing i, s, a, all vᵢ, h.

Greedy takes h and X in P and g and Y in Q. Remove h,g, contracting
h in A and g in B. The sole mark is a. The prefix has E consisting
of the xᵢ, U consisting of the uᵢ and s, and Z consisting of the zᵢ.
In A each zᵢ has support xᵢ, vᵢ and, for i > 1, xᵢ₋₁. The last
edge goes across rows, as does xₘ → s. Hence the dependency depths
of z₁ through zₘ and s are at least 1 through m+1, and a needs s.
Both paying and restarting at a also have cost at least m+1.

The simple choice C = Z costs m since modulo Z the xᵢ are the
independent partial sums of uᵢ. But at E ∪ U each zᵢ uses just
uᵢ among U, and that label shares its column via xᵢ. Thus C = E
costs zero. This separates the estimates for this orientation.
The actual pairs xᵢ,zᵢ and vᵢ,uᵢ and a,s give a perfect matching.

[Lean](../../LinearMatroid/PrefixPivot.lean) checks the two-contraction
distance on arbitrary scans, its combination with the common rank
gap, and the resulting batch bound conditional on the local coin
tests. The choice of contraction, prefix matching, construction
of the tests, Hall step and example are written arguments.
