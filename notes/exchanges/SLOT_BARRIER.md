# Eight exceptions can force linearly many false pairs

[Matching outside a smaller problem](EXTERIOR.md) bounds the
remaining disagreement by placing matched labels on either side
of a scan. It removes the dense attachments at zero rank cost.

Can we save the [two-position test](TWO_SLOTS.md) by ignoring a few
labels in each target-free rectangle, or by splitting at low rank
first? **Neither suffices, even together.**

For every even m ≥ 2 there are two greedy orders on one rational
matroid, with at most eight exceptions, leaving 16m labels on each
shore. The surviving target graph has a perfect matching. It has a
target-free rectangle D × S with |D| + |S| = 16m. For **every**
[rank split tree](RANK_SPLIT.md) of total price p < m/2, some leaf

* retains at least m−p labels in each of the 32 groups below,
* has two different local matroids, and
* on the restriction of this rectangle requires at least m/2−p
  further labels dropped to pass the two-position test, even choosing
  the direction and order after the drops.

In particular the sum of split price and required drops is at least
m/2. At the root every auxiliary order creates at least m/2 disjoint
false slot pairs in the rectangle. This concerns the sufficient test
that tries to avoid every false pair. It gives **no lower bound on
optimisation** or even on robust matching. For example, a method that
recognises the diagonal matching below can stop immediately.

## The idea

First build two opposite copies of the crossed obstruction. Give each
crossing many witnesses using a matrix change of rank two. This alone
would allow a cheap split. Then connect all groups through a chain
of additional groups. It carries high rank in the full exchange
graphs, but every edge attaching it to the old labels is ordered
the same way by P and Q. Thus neither improving graph notices the
attachment. The difference between these two notions of connectivity
is the reason that rank splitting can be unnecessarily expensive.

## Conventions

Write A with rows Y and columns X, and B with rows X and columns Y.
Their nonzeros specify the two fundamental graphs. In the first
local matroid X consists of unit vectors and Y has coordinates A.
In the second the roles reverse and X has coordinates B. At the end
we realise both by removing exceptions from one pair of bases.

A matrix block marked * has generic rational entries. We only require
finitely many nonvanishing conditions. It suffices that each is
possible separately, since after clearing denominators the product
of the corresponding nonzero polynomials cannot vanish on all rational
inputs. Call a square block dense here if every square minor is nonzero.
In particular each submatrix has the largest possible rank.

## One direction

All groups have m labels. On X use a,b,c,d and on Y use α,β,v,u.
Start with the following matrix and its inverse.

                  a b c d                   α β v u
              α   * . . .               a   * . . .
          F = β   * * . .        F⁻¹ =  b   * * . .
              v   * . * .               c   * . * .
              u   . * . *               d   * * . *

Dots mean zero. On the right the stars denote nonzero blocks obtained
by triangular inversion. For example the d,α block is a product of
invertible factors along the path through b. Individual entries can
be made nonzero by specialising the factors. Diagonal blocks on both
sides are dense since inversion permutes invertible matrices.

Change F⁻¹ to G by adding a common nonzero scalar to every entry of

    a × β,     a × U,     b × v,

where U consists of the first m/2 members of u. This adds at most
two to the rank of the difference since there are just two nonzero
row types. G is invertible for generic scalar by setting it to zero
to witness a nonzero determinant. Use F for A and G for B. Take

    P    a α c v b β d u
    Q    v β α b u a c d.

Every row support precedes its row label in the corresponding order.
In the original A improving graph u can only reach d and u, since
b precedes u in Q and d only touches u. In the B improving graph v
can only reach c and v, since v precedes b in P and α precedes c.
Thus (a ∪ b) × (u ∪ v) is target-free.

Yet take one surviving label each from a,b,U,v and a hub from β.
Whatever the auxiliary X order, a and b share a slot row through
the hub, which has both kinds of edges to both. If a precedes b,
the interval of U contains them both, using its B edge at a and
A edge at b. Hence (a,U) is a slot pair. If b precedes a, we get
(b,v) instead. This argument uses only the indicated labels, even
when the column graph is restricted to the sampled shore of the
rectangle. The hub need not be sampled.

## Both directions

Take a mirrored copy first, interchanging X with Y, F with G and P
with Q. Primes denote this copy. The two matrices on the old groups
are now

    A₀ = diag(G,F),        B₀ = diag(F,G).

The rank of B₀−A₀⁻¹ is at most four since F−G⁻¹ = G⁻¹(G−F⁻¹)F.
Concatenate the mirrored order and the unprimed order in each case.
The old rectangle takes a,b,v′,u′ on X and u,v,a′,b′ on Y.
It is target-free. The mirror supplies the obstruction to every
auxiliary Y order.

## Connecting the groups without changing the target test

Add X groups z₁,…,z₈ and Y groups w₁,…,w₈. Let T be the product
of two block lower bidiagonal matrices. Both have generic invertible
diagonal blocks. The first has generic blocks immediately below the
diagonal in even rows (numbering from 1), the second in odd rows,
and all other off-diagonal blocks vanish. Each factor's inverse has
the same pattern, since its off-diagonal steps cannot concatenate.
Thus T and J = T⁻¹ have lower bandwidth at most two in blocks.
The diagonal blocks in both and the first subdiagonal blocks of T
are dense generically, since each is a product of independently
variable invertible matrices.

Let E have generic entries only in block row w₁ against all old X.
Let L have generic entries only in block column z₈ against all old Y.
Use

    A = [ A₀    L ]       B = [ B₀       −B₀ L J           ]
        [ E     T ]           [ −J E B₀   J + J E B₀ L J   ].

Since L J E = 0, block elimination gives the inverse of A by replacing
B₀ with A₀⁻¹ throughout B. The difference factors as

    B−A⁻¹ = [ I ; −J E ] (B₀−A₀⁻¹) [ I , −L J ].

Thus the change still has rank at most four.

Insert the new labels in increasing index order within each listed run.

    P   z₄…z₈  w₆…w₈  (old P)  z₁…z₃  w₁…w₅
    Q   w₂…w₈  z₈     (old Q)  w₁     z₁…z₇

For A, every old X precedes w₁ and z₈ precedes every old Y in
both orders. For B, only z₁…z₃ can touch old Y and only w₆…w₈
can touch old X. Again the basis endpoint precedes the outsider in
both orders. The inner blocks respect their own orders by bandwidth,
including the correction from w₆…w₈ to z₁…z₃ in B.

Consequently the new groups do not connect to the old ones in
either improving graph. Add all z labels to D, keeping S unchanged.
The rectangle is still target-free and now its size sum is 16m.
Pair corresponding labels of the two shores in each diagonal block.
Every such edge is present in both graphs and reverses, giving the
claimed perfect matching.

## Realisation by actual exceptions

Factor B−A⁻¹ = H K through t ≤ 4 coordinates. Take unit vectors as
the entire first basis, and the rows of the following matrix as the
second basis.

    M = [ A    A H       ]
        [ K A  I + K A H ]

The Schur complement of A is I, so M is invertible with top left
inverse block A⁻¹ + H K = B. In P place the t extra unit vectors
first and t extra rows last. In Q do the opposite. The support
inequalities already checked give both greedy optima. Removing the
2t extra labels leaves precisely the promised two matrices.

## Why every cheap tree retains the obstruction

Orient the full exchanges from basis to outsider. On the 32 groups
keep the two directions of every diagonal block, all old X to w₁,
zᵢ to wᵢ₊₁ for 1 ≤ i < 8, and z₈ to every old Y. These 55 dense
blocks give a strongly connected directed graph.

At any node the matrices restrict to submatrices. For a split with
left child first, the price is exactly

    rank A[Y_left,X_right] + rank B[X_left,Y_right].

Indeed the unit vectors on the left account for the subtracted
cardinality. For the cut argument **reverse** each dense arc so it
goes from matrix row to column. Strong connectivity persists.
For each reversed arc i → j the price c is at least min(lᵢ,rⱼ),
where l and r count labels in the children.

Suppose every current group has more than 2c labels. If any lᵢ > c,
then every successor has rⱼ ≤ c and hence lⱼ > c. Propagation and
the existence of incoming arcs give rⱼ ≤ c everywhere. Otherwise
lᵢ ≤ c everywhere. Follow the child losing at most c per group.
With total price p < m/2 this argument continues to a leaf, since
after spending q each group has at least m−q > 2(p−q) labels.

This leaf cannot have identical matroids. In B a surviving unprimed
a label lies in the span of its B support. In A project onto surviving
d coordinates. The only members of that support with nonzero
projection are the surviving U labels. Indeed additional w labels
in the support have indices 6–8 and E is zero there. The U projections
are independent by density of F[u,d], since there are more than m/2
surviving d labels. The a label projects to zero. So in A, if it is
spanned at all by that support, it remains spanned upon removing U.
In B removing even one of these nonzero coordinates destroys spanning.
At least one survives. This witnesses a rank disagreement.

Finally each group in the crossed obstruction, including the half
group U, retains at least m/2−p labels. Dropping fewer from the
rectangle cannot empty any one of them, and the same holds for the
mirror. Apply the two cases above. At the root use m/2 disjoint
choices of the four endpoints to obtain disjoint false pairs.

## Verification and scope

[Lean](../../LinearMatroid/SlotBarrier.lean) proves the propagation,
arbitrary tree bound and necessity of emptying a group given the
crossed pattern. [TwoSlots.crossed](../../LinearMatroid/TwoSlots.lean)
proves the local two-case implication. The representation, rank
calculations and application are written proofs.

Run `python3 experiments/slot_barrier.py` to test m = 2,4,6 over
a prime field. It checks completion and inversion, all square minors
of the 55 indicated blocks, the orders, rectangle and diagonal
matching, and samples auxiliary orders on each shore.

The example has only a constant number of runs in both orders, so
[batch promotion](BATCH_CELLS.md) also handles it. A possible next
step is to charge rank only for edges that can improve during the
scans actually used. The attachment above would then cost nothing
for P and Q. Keeping that property during auxiliary scans is the issue.
