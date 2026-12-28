# The part of a representation that matters in one order

[Dyadic rectangle completion](TILE_PIVOT.md) gives linear expected
comparisons for representable matroids when one prescribed release
per level has linear area. The final optimum alone need not control
those releases.

[Hidden quotients](../graphic/HIDDEN_FRAME.md) give expected linear comparisons
when the specified entries agree with an unknown bounded-rank matrix
plus an unknown matrix with at most two nonzeros per column.

Fix a represented matroid in basis coordinates [I | A], with rows
indexed by basis labels B and remaining columns by T. Write G(A) for
the minimum basis in a common strict order on B ∪ T. Specify only
entries (b,x) where x is cheaper than b. All completions and ranks
are over the original field.

**Theorem.** Define μ(D) as the minimum rank of a matrix agreeing with
D on the specified entries. Then

    |G(A) − G(C)| ≤ μ(A−C),       μ(D) = |G(D) − B|.             (1)

Every reference matrix C is allowed, even if it has different column
dependencies. The bound is exact when C is zero.

## Proof

For any cheap prefix P put X = T ∩ P and Y = B − P. Its rank is

    |P ∩ B| + rank A[Y,X].

All entries in this rectangle are specified. Thus completions agree
on every prefix rank and have identical greedy answers.

For any completion of D, every winning outsider column is independent
of earlier columns even after allowing the earlier unit vectors.
This gives the lower bound on μ. For equality process outsiders in
order. Keep winning columns unchanged. For each losing x, its original
column is spanned by earlier winning outsider columns together with
earlier winning unit vectors. Drop the unit terms from such an
expression. They affect only unspecified entries. The resulting
completion has rank at most the number of winning outsiders.

Take a minimum-rank completion R of A−C. Then G(A) = G(C+R).
Project both representations [I | C] and [I | C+R] modulo the image
of R. Their images coincide and have rank |B|−rank R. Every greedy
winner in the projection wins in both originals since a linear
dependence persists under projection. This proves (1).

The all-zero pattern on unspecified entries is generally a poor
choice of completion. For an all-ones matrix and order
x₁,b₁,x₂,b₂,…,xᵣ,bᵣ, zero filling gives a triangular matrix of
rank r. Keeping all ones gives rank one, exactly the single miss.

## Using the identity without learning the pattern

For a menu of L matrices C in these same coordinates, the true cost
μ(A−C) is precisely the error of **the same basis B** in each
auxiliary matroid [I | A−C]. The [shared sample](../sampling/SHARED_SAMPLE.md)
proof applies unchanged. Sort one p-sample and compute the projected
penalty of B in each auxiliary matroid. Choose the lowest penalty.
Solving just the selected reference C gives expected error at most

    2 (min_C μ(A−C) ln 2 + ln L) / p².

The reference solve costs extra. The minimum completion may depend
on the unknown order. Neither that completion nor its rank has to be
computed to run the test. In particular one may use the smaller of
this score bound and the matching bound of [improving cuts](../exchanges/IMPROVING_CUTS.md)
when designing the algorithm in advance. A block diagonal C obtained
by zeroing cross entries gives exactly the block minors. Any cover
of the specified nonzero cross entries gives a completion of rank
at most its size by zero filling and separating covered rows and
remaining covered columns.

The proof is mathematical. [Exhaustive checks](../../scripts/check_ordered_matrix.py)
compare the claimed minimum with all binary completions at small size.

[Bounded-depth linear circuits](../certificates/WIRE_GAP.md) give a sufficient
condition using partial matrices after comparisons. A gap in gate
fan-ins makes the rank cost smaller than the local nomination score.
