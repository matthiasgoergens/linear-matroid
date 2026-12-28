# Large overlap can coexist with perfectly balanced uncertainty

For [ordered buckets](../pivots/IDEAL_CORE.md), the minimum overlap I of
two possible greedy answers equals the best majority score A
obtainable using an auxiliary matroid. For general comparison
transcripts even **I = n/12 and A = 0** can occur. The score is
zero in both polarities. Every label is a winner on exactly two
of four compatible orders.

This survives replacing each pair in the example by **any matroid
given as two disjoint bases** of equal prescribed size across blocks.
For example one can use simple cosimple graphic matroids, taking
the cycle matroid of K₄ and two complementary Hamiltonian paths.
The result concerns a fixed transcript. Six more comparisons solve
the smallest example.

## A positive result near ordered buckets

Let T be any set for which the induced transcript on the other labels
is an ordered sequence of buckets. On every matroid,

    I − 2 rank(T) ≤ A ≤ I.

In fact even the [ordinary contraction score](../certificates/MAJORITY_CORE.md)
achieves the lower bound. The set T need not be small or cheap.
For instance it could consist of very many parallel labels spread
throughout the order. Use the **transitive closure** before dropping T.

Provisionally contract T. For any two compatible orders on the
remaining labels, extend both to global orders. This is always possible
because adding a linear extension on an induced subset cannot create
a cycle. Any cycle would compress to a contradiction on the subset
by transitivity. The two contracted answers are contained in the
respective global answers, each losing exactly rank(T) winners.
Consequently their overlap is at least I − 2 rank(T). Apply the
[exact bucket formula](../pivots/IDEAL_CORE.md#ordered-splits-and-buckets)
there. A further contraction in the bucket problem is just a single
contraction together with T in the original, and its candidate list
remains valid. This proves the bound.

Thus an alternative sufficient preparation in the smaller orientation
is to give an expected linear positive gap between I and twice the
least rank needed to leave buckets, in the rank range of MAJORITY_CORE.
The preparation can be adaptive. The choice of T costs no comparisons.

## Two parameters of a directed graph

Take a loopless directed graph on m vertices, allowing opposite arcs.
At each vertex v make a rank-one pair xᵥ,yᵥ. The whole problem is their
direct sum. The only known comparisons are

    yᵤ < xᵥ    for each arc u → v.

These form a height-two order. Call a vertex active when x wins.
The possible active sets are **exactly the induced acyclic sets**.
Indeed along any arc between active vertices yᵤ < xᵥ < yᵥ.
Conversely put inactive y labels first, then active pairs in a
topological order with x before y, then inactive x labels.

Consequently I is the minimum number of vertices to remove so that
the remainder partitions into two induced acyclic sets. Two answers
agree on exactly the vertices outside the symmetric difference of
their active sets. That difference partitions into the two active
differences, both acyclic. Conversely use the two parts themselves
as active sets.

There is a different exact formula for A. Write D(v) for the
in-neighbours of v. Choose a subset S of vertices and **any** matroid
N on S such that

    D(v) ∩ S spans v in N,     for every v in S.

Then A is the maximum of 2 rank(N) − |S| over these choices.

**Sufficiency.** Solve N on the y labels of S. At every active v
all its incoming y labels precede yᵥ. The span constraint makes it
lose in N, as required. At every inactive vertex y already wins.

**Necessity.** Consider any auxiliary problem of rank w. Delete all
labels never taken on any compatible order. Each compatible optimum
remains available, so the rank and answers are unchanged and the
score cannot decrease. Now the problem cannot include xᵥ without
yᵥ. On an order where the auxiliary solver takes xᵥ, move yᵥ to the
front. This is legal since yᵥ is minimal. If yᵥ is absent from the
auxiliary ground the visible order does not change, contradicting
safety because xᵥ now loses.

Write T for vertices with both labels present and S for those with
only y. Put every y before every x. Since the original answer contains
only y labels, the restriction of the auxiliary matroid to its y
labels has rank w. In that restriction contract the y labels of T.
The resulting N on S has rank at least w−|T|, so its score is at
least the original 2w−2|T|−|S|.

For v in S, start a global order with the y labels of T and all
incoming y labels of v, then xᵥ, then yᵥ. This is legal. The original
pair chooses xᵥ, invisible to the auxiliary matroid. Thus yᵥ must
lose there with exactly the indicated visible predecessors. This
is precisely the required span in N. In particular an arbitrary
auxiliary matroid using both kinds of labels cannot do better.

## Six vertices suffice

Make three groups A,B,C of two vertices each, numbered 0 and 1.
Inside each group draw both arcs. For each i,j in {0,1}, take the
triangle

    Aᵢ → Bⱼ → C_(i xor j) → Aᵢ.

Reverse the entire triangle if i = 1. Every cross-group pair appears
in exactly one triangle. The four even-parity triples are cyclic.
The four odd-parity triples are acyclic, with these topological orders.

| indices A,B,C | topological order |
|---|---|
| 001 | C₁, A₀, B₀ |
| 010 | C₀, A₀, B₁ |
| 100 | B₀, A₁, C₀ |
| 111 | B₁, A₁, C₁ |

Two acyclic parts covering all vertices would have to split each
group because of its opposite arcs. This gives complementary triples,
one of which has even parity. Removing one vertex suffices, using
001 and the two vertices A₁,B₁. Therefore I = 1.

Choose the four odd triples equally often as active sets. Each vertex
is active twice, so every one of the twelve labels wins twice. For
any auxiliary support U each answer has at least w winners in U.
Averaging gives w ≤ |U|/2, proving A = 0. The same holds after
reversing and dualising since answers complement. Even a nonnegative
weighting of the support cannot give a guaranteed strict majority
by weight. Direct sums preserve the linear gap. One can synchronise
the same four choices across all copies.

## Arbitrarily large blocks

Replace each pair by a matroid partitioned into two bases Xᵥ,Yᵥ
of size b. Use direct sum across vertices, imposing **every** comparison
from Yᵤ to Xᵥ for each arc u → v. This transcript can be obtained
with linear comparisons for a fixed graph by comparing maxima with
minima, retaining just the cross inequalities for the statement.
If the internal comparisons are retained too, use a fixed order
inside each individual X and Y throughout the four witnesses.

Call v active if at least one Xᵥ label wins. Some Xᵥ label then
precedes the last Yᵥ label since all Yᵥ together would fill the rank.
Along any arc into an active vertex the maximum Y priority therefore
increases strictly. The active set is acyclic as before. Conversely
the topological construction realises all-X answers on active blocks
and all-Y elsewhere. Thus the four witnesses keep every label balanced.

For any two answers the union of the two active sets misses at least
one vertex, since a cover by acyclic sets can be made disjoint.
Both answers take the whole Y basis there, hence overlap by at least b.
The two disjoint active parts covering five vertices attain b.
So I = b on 12b labels and A remains zero. For m general the same
proof multiplies I of the pair instance by b.

This rules out deriving a majority on the same transcript from
pairwise overlap alone. An algorithm can still ask further questions
or solve the component problems. In particular this is no comparison
lower bound for arbitrary matroids.

## Checks

[Lean](../../LinearMatroid/PairOverlap.lean) checks the increasing positions,
span implication, overlap inequality, normalisation arithmetic and four-answer obstruction.
On the six-vertex graph it checks by kernel reduction that no mask
and complement both survive the acyclicity test, that the five
specified sets are acyclic and that the four triples are balanced.
The test removes all sources six times. Every nonempty acyclic
induced graph has a source, whereas a cycle survives every removal.
The general constructions and block argument are written proofs.
