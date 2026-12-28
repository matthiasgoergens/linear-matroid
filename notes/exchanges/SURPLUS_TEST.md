# Vary the candidates instead of contracting the prefix

[Reorder a surplus test](SURPLUS_ORDER.md) bounds matching loss
by a feedback vertex set of three exchange graphs with precedence
constraints. Binary examples separate the bounds and exhibit cycles.

The contraction price in [the prefix method](PREFIX_PIVOT.md) can
be arbitrarily large even in auxiliary rank one. We can bypass it
by watching which **basis labels** lose when we insert candidates.
This gives a bound of four additional misses in rank one whenever
all Y labels precede the first mark, with no condition on the
prefix switch or number of runs. A weaker sufficient condition
allows arbitrarily many later Y labels.

Use the [common basis reduction](RESTART.md#the-objects-used-in-the-test)
with n ≥ d−k labels per shore. In A the P basis is X, and in both
A and B the Q basis is Y. R dominates both and has rank n+w.
Assume w > 0. In Q mark the X winners of R. Let E,F be the X,Y
labels before the first mark, and write L = Y − F.

## Three parts of the matching

1. Scan E ∪ F in P order in A. The winners are E ∪ U. Match E to
   Z = F − U by [prefix dots](PREFIX_PIVOT.md#why-the-two-pieces-fit).
2. Put F first in A and scan the rest in P order. Write W for
   the remaining winners and T = X − (E ∪ W). We will match T
   to U. This is the new step.
3. Match W to L by the [run argument](BATCH_SPAN.md#test-an-independent-set)
   starting just after the first mark.

For step 2, W consists only of X labels since moving F forward
cannot create other winners. E is spanned by F, and F ∪ W is a
basis, so |W| = |L| and |T| = |U|. For step 3, moving E and the
first mark into their Q positions has no effect after F in A or
B. They are already spanned. In every subsequent test one can
therefore use the actual Q prefix. For a Hall obstruction in W,L
the starting W labels all win and all must eventually lose. The
run argument bounds the loss by four times the sum over subsequent
Y runs of the number of marks still to come.

## How much do late labels cost?

Choose an order P' preserving P on X ∪ F and preserving every
cross-column B exchange y → x at Y (y must come first). P works.
We may delay each member of L until just before its first required
X successor, putting unconstrained labels last. On

    J = E ∪ W ∪ Y

scan A in P' order. Let ℓ count the winners in L. **Step 2 loses
at most 4w + 2ℓ pairs.** The whole matching thus misses at most

    4w + 2ℓ + 4 Σ_{later marks x} j(x)

out of n, where j counts Y runs after the first mark and before x.
The last sum vanishes for w = 1. If no member of L has a cross-column
B exchange, we can put all of L last and ℓ = 0 since F ∪ W is a
basis. More generally it suffices that every such delayed label is
spanned by earlier labels of E ∪ W ∪ F. The order P' serves only
to test T against U. The other parts still use the original orders.

### Proof of step 2

Vary a set V ⊆ T. Compare the following greedy scans in P' order.

* The row scan uses A on K = E ∪ W ∪ F ∪ V.
* The column scan uses B on K ∪ L.

In the row scan **all present X win** by restriction from P. The
members of Z still lose by restriction in the other direction from
E ∪ F. Thus exactly |V| members of U lose since K contains the
basis F ∪ W. In particular every U member starts as a winner at
V empty.

The bit at u in U depends only on earlier V members in its row.
Indeed E always wins and can be contracted. At the remaining
basis X − E of A/E every F label has support in its own row,
since all remaining X are later in Q. This gives a direct sum
by rows even before restricting the candidates. In the column
scan the bit depends only on earlier V members in its column.
All Y are present and cross-column B exchanges are respected,
so the [zero crossing theorem](IMPROVING_CUTS.md) applies at Y.

For each V the two scans disagree on at most **2w + ℓ** members
of U. First insert L in the row scan. At most ℓ of the inserted
labels win because deleting V preserves their wins. Insertion
cannot create new winners on K, whose rank was already full,
so at most ℓ old winners are lost. Now the two scans are on the
same restriction. Their answers are both contained in the R answer
and have size n, so differ on at most 2w labels.

Take D ⊆ T, S ⊆ U with no allowed pair between them. At V = D
at least |D| + |S| − |U| members of S lose in the row scan. Take
V to be the members of D in independently selected fair red rows.
Each such losing u now loses exactly when its row is red. Its
column bit does not depend on its row coin since every D member
sharing both parts follows u in P (all T follow U in Q). Hence each
contributes half a disagreement in expectation. The preceding cap
and bipartite matching duality prove the claim.

[Lean](../../LinearMatroid/SurplusTest.lean) checks the scan error bound
from rank axioms, the monotonicity of late winners and the coin
bound given local tests. To use the existing coin interface, mark
candidates following u as already present in its test mask and
ignore them in both local functions. The matching construction,
locality and Hall arguments and family below are written proofs.

## Every legal contraction can be expensive

Over the binary field take independent coordinates h, s and
uᵢ,zᵢ,vᵢ for i = 1,...,m. The Y labels are all coordinates except
h. With e₀ the zero vector, X consists of the following labels.

    eᵢ = eᵢ₋₁ + uᵢ + zᵢ
    bᵢ = uᵢ
    xᵢ = zᵢ + vᵢ
    a  = s + eₘ + h

Add g = h + z₁. Use distinct labels for equal vectors. Take

    P = h, (xᵢ,bᵢ,uᵢ,eᵢ,zᵢ,vᵢ) in increasing i, a,s,g
    Q = g, (uᵢ,zᵢ,eᵢ,vᵢ) in increasing i, s,a, all xᵢ,bᵢ, h.

Greedy takes h and X in P, and g and Y in Q. Remove h,g, contracting
h for A and g for B. Only a is marked. E consists of the eᵢ, Z
of the zᵢ and U of the uᵢ,vᵢ and s. At Y in B each uᵢ shares a
column only with bᵢ. Indeed all eⱼ using uᵢ follow it in P, and
so does a. At X in A the supports of zᵢ use eᵢ, bᵢ and (for i > 1)
eᵢ₋₁. The last edge crosses rows, as does eₘ → s, so the
[prerequisite depth](PARALLEL_SPAN.md) of s grows at least as m+1.

Take any proposed prefix contraction C from E ∪ Z with C ∪ U a
basis in B. If zᵢ is absent from C, every member of C has equal
uᵢ and zᵢ coordinates. In the representation of xᵢ at C ∪ U,
the zᵢ coordinate forces a contribution of one to uᵢ from C.
Thus uᵢ itself is needed to cancel it. After contracting C this
gives a cross-column exchange uᵢ → xᵢ reversing in P. Hence the
only admissible choice is Z. Its cost is m, since the eᵢ modulo
Z are independent partial sums of the uᵢ.

Here L is empty, so the new bound is four. The actual matching is
perfect via eᵢ,zᵢ and bᵢ,uᵢ and xᵢ,vᵢ and a,s. This separates proof
methods for this orientation. [The finite check](../../experiments/surplus_test.py)
enumerates all candidate contractions through m = 8.
