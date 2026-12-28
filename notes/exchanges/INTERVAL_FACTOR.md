# The interval budget alone really loses a logarithm

[Short paths can lose a logarithm](LONG_DETOURS.md). With two true
optima on a binary matroid, imposing any fixed path length loses
Ω(k log k) extra pairs after k exceptions, even for a matching
against disjoint paths.

The [pair bound](PAIR_BUDGET.md) used surprisingly little of the
optimality of G. For G it sufficed to know that

* G is a basis, complementary to H,
* every surviving reversed G pair bᵢ,yᵢ has bᵢ before yᵢ in P.

Here define the G graph by feasible exchanges improving G under Q,
and the H graph by feasible exchanges improving H under P. As before
H is optimal under Q. The initial perfect matching at G still exists:
apply [feasible inversion matching](EXCHANGE_PACKING.md) with the
auxiliary order listing G first. None of the remaining steps requires
P optimality at G. Thus the same O(k log(1+k)) loss bound applies.

**This weaker theorem is sharp, even over the binary field.** For
t = 2^h we will delete k = 2t labels and leave

    n = t + ht/2

pairs at G, each reversed between P and Q. The surviving H graph is
empty. In particular **no** pair survives in both component partitions.
The construction even has just t marks in the interval proof.

This is not a counterexample to linear loss for two optima. It isolates
a condition that any improvement must exploit, directly or indirectly:
for *every* nonpaired G exchange bᵢ → yⱼ the optimality hypothesis
also puts bᵢ before yⱼ in P. A true Q order and correct P comparisons
on the paired edges alone cannot substitute for that global condition.

## A low-rank matrix with two kinds of entries

Give index i an interval [yᵢ,bᵢ] in Q. In P list consecutive pairs
bᵢ,yᵢ in some order. Construct two t-bit vectors eᵢ,fᵢ per index.
We want eᵢ·fᵢ = 1, and every off-diagonal one eᵢ·fⱼ = 1 to be
of one of the following kinds:

* **C.** Interval i lies strictly to the left of j in Q.
* **D.** The intervals overlap and pair i precedes pair j in P.

Put the diagonal in C. This splits the product EF = C + D, with
E having rows eᵢ and F having columns fⱼ. All arithmetic is binary.

Start with one pair and e = f = (1). Double the dimension from a
to 2a. Make left and right copies L,R of the old construction, plus
a new group T with one index per old coordinate u (a unit vector).
Use these vectors:

| group | e | f |
| --- | --- | --- |
| L | (e,0) | (f,0) |
| R | (0,e) | (f,f) |
| T | (u,u) | (0,u) |

In Q open all T intervals, place L then R, then close all T intervals.
In P take R then T then L. Within each copy keep the old orders.
The only potentially nonzero new off-diagonal blocks are L to R
(kind C), R to T and T to L (both kind D). In particular T to R
vanishes by binary cancellation. The T diagonal block is the identity.
The recurrence n(2a) = 2n(a) + a gives the stated size. F has full
row rank by induction using the L and T columns.

## Realise both graphs in one matroid

Use the y labels and t extra y labels as the coordinate basis H.
Take as G the b labels and t extra b labels given by the columns of

    [ D   E ]
    [ F   I ].

The Schur complement of I is C, unit triangular in the interval
order. Thus G is a basis and the top left block of the inverse is
C⁻¹. Every off-diagonal one of C⁻¹ still goes strictly left to right
in Q, by transitivity along paths in the finite geometric series.

Put extra y labels first and extra b labels last in Q. Every H support
precedes its outsider, so H is greedy. Put extra b labels first and
extra y labels last in P. Delete all extras from the two graphs.

* At H the surviving supports are D. Each yᵢ in the support of bⱼ
  precedes bⱼ in P. There are no improving edges.
* At G the surviving supports are C⁻¹. Only diagonal entries give
  improvements in Q. All these improvements reverse a P comparison.

The restriction to the surviving labels has rank n+t by the rank
of F. Every y wins in Q there, leaving exactly t winning b labels
as marks. Thus even the actual common restriction and the two actual
contractions in the interval argument exhibit the logarithmic gap.

## Where the original hypothesis fails

Already at height one, for the two leaf indices L and R we have
(C⁻¹)_{L,R} = 1. The same is true in every embedded bottom copy:
in left, right, new-group block order C is block upper triangular,
so inversion preserves its diagonal blocks up to inversion. But P
lists R before L. Thus b_L can be replaced by the earlier y_R.
A verifier for the purported G would find a violation.

In fact the failure is substantial. Fixing the extras according to
H makes every ordinary b lose in P. Undoing those fixings changes
at most 2t ordinary bits by [the fixing bound](IMPROVING_CUTS.md).
So the true P answer cannot be close to G at large heights.

## Checks

[Lean](../../LinearMatroid/IntervalFactor.lean) verifies the recursive binary
dot products, the allowed block support and the size recurrence for
every height. The order interpretation and matrix-to-matroid reduction
are written proofs. [An executable check](../../experiments/interval_factor.py)
builds and inverts the full matrices for heights zero through seven,
checks both support conditions and counts the violations at G.
