# Sharing a cut without a field

[Matrix repair](MATRIX_REPAIR.md) used two projected spaces and
a dimension inequality. The shared connectivity bound itself
has a proof by ordinary submodularity. We give two versions.
The second works with **any** mixture of deletions and contractions
on the input, with no auxiliary extension to construct.

Throughout, connectivity on a smaller ground means connectivity
of the trace. Priorities are strict and cheap first.

## 1. Four contractions in one ambient matroid

Let N have ground E plus disjoint auxiliary sets A and B.
For a set S of auxiliaries let N_S denote contraction of S and
restriction to E. Write

    P = N_empty,   M = N_A,   L = N_B,   Q = N_{A∪B}.

M is the target and L the proxy. P lifts both and Q is a quotient
of both. For any subset S of E use the nonnegative quantity

    i(S) = r(S+A) + r(S+B) − r(S) − r(S+A+B)

with ranks in N. For X,Y partitioning E the exact identity is

    λ_P(X) + λ_Q(X) + i(X) + i(Y)
      = λ_M(X) + λ_L(X) + i(∅) + i(E).

Expand each connectivity after contraction. The four terms
with X group into i(X), and likewise for Y, the empty set and E.
In particular when the auxiliaries are rank-additive both initially
and over E, the two outside corners together cost at most the two
inside corners. It suffices that A∪B is independent and E spans N.

Solve L to get H. Run the two [quotient filters](MATRIX_REPAIR.md#2-two-tasks-one-proxy-basis)
using Q restricted to H and P* restricted to E−H, dualising each
restriction for sampling. The two task ranks are r(L)−r(Q) and
r(P)−r(L), summing to r(P)−r(Q) ≤ |A|+|B|. The two samples
together cost at most λ_M(X) whenever λ_L(X)=0 and both endpoint
i terms vanish. The exact identity also tells us how much to
allow when these hypotheses fail.

**Matrix realisation.** For A₀ = C + UV as in matrix repair, use
the stacked matrix on E with top rows [I | C] and bottom rows
[0 | V]. Add two groups of k auxiliary columns, respectively
[−U; I] and [0; I], with the semicolon denoting vertical stacking.
Contracting the first group leaves [I | A₀], the second [I | C].
The groups together are independent since U has full column rank,
and E spans since V has full row rank. This proves the joint
bound even before restricting to the proxy optimum and its
complement. It avoids tracking a basis change.

The quotient conditions alone do not suffice. Let M=L be the
direct sum of two coloops and two loops, with one of each in
each block. Take Q by making the two coloops parallel, keeping
the loops. Take P* by the same operation in the dual. These
are common quotients in their respective orientations. Both
filter tasks cross the block cut with connectivity one whereas
the target and proxy have zero connectivity there.

## 2. Put deleted and contracted labels back into different pools

Take any disjoint C,D in an arbitrary target M on E. Use

    L = M/C ∖ D,     P = M ∖ D,     Q = M/C.

The grounds now differ. For every test X,

    λ_P(X) + λ_Q(X) ≤ λ_M(X) + λ_L(X).                       (1)

Indeed diminishing returns gives

    r(X−D) + r(X∪C) ≤ r(X) + r((X−D)∪C).

Add the same bound on E−X and subtract the common normalisation
r(E−D)+r(E)+r(C). This proves (1) even if C is dependent or D
contains coloops. No auxiliary elements are needed.

Solve L exactly, obtaining H. Put the deleted labels with the
proxy winners and the contracted labels with its losers,

    W = H ∪ D,     Z = E−W.

The two filter tasks are

    (Q|W)*      in reversed priority,
    (P*|Z)*     in ordinary priority.

Every Q winner outside D wins in L by restriction. Thus W contains
the Q optimum. Every Q winner wins in M, by releasing contractions.
Dually Z contains the reversed-dual optimum of P*, and these
labels lose in M. This proves that task rejections certify winners
on W and losers on Z. In particular the decisions initially
imposed on C,D may all have been wrong.

Writing p₀ = r(E−D), c = r(C) and m = r(E), we have |H|=p₀−c.
The two task ranks are exactly

    |W| − (m−c) = |D| + p₀ − m = r*(D),
    |Z| − (|E−D|−p₀) = c.

At sample rate p the expected sample volume is p|E| and expected
residual volume is at most (r(C)+r*(D))/p. The samples are minors
up to duality. By (1) they share one copy of every test cut along
which the proxy separates. This remains true for samples chosen
after learning H. Residual connectivity costs one further copy.

## 3. A sufficient condition on arbitrary matroids

Use nested root partitions at the successive scales of the
[matrix schedule](MATRIX_REPAIR.md#5-the-schedule-and-the-model).
Suppose in each current minor N, in either orientation, with
traced partition of maximum connectivity k, one can choose C,D
such that

* r_N(C)+r_N*(D) ≤ c k for one fixed c,
* every component of N/C ∖ D lies in a single traced block.

The choices may change completely between calls. Then the
coefficient-4 profile theorem in that schedule holds for these
matroids without any representation assumption. Indeed solve
the proxy componentwise and apply Section 2. Every future test
is a union of current blocks and so has zero proxy connectivity.
Thus the expected size recurrence holds with c in place of 10
in the bound on total task rank per unit k. One may also mix
this rule with any other rule having the same bounds.

For example, in the binary pair construction of
[Section 6](MATRIX_REPAIR.md#6-why-the-earlier-ordered-split-criterion-is-insufficient),
contract a whole pair and delete a second whole pair. The first
contraction kills the all-ones direction, making each remaining
pair parallel. The deletion breaks the sole relation between the
remaining directions. Thus a single step takes total task rank
at most four, although every small-component ordered split costs
nearly half the ground size. This example concerns one step.

The sufficient condition is not automatic. Take two long blocks
of size 2s with individual uniform capacity s and a total cap
2s−1. Their cut has value one. At rank bill below s, both C and
D have size below s, since sets up to s are independent and
coindependent. Each block still has at least its residual capacity
available after both operations, and each residual capacity is
positive. The total cap is still one below their sum. Hence that
cut cannot separate. A cheap ordered split works here simply by
putting one block first.

[Lean](../../LinearMatroid/AnchorSquare.lean) proves the exact
four-corner identity from monotone submodularity, the shared bound,
the two-shore inequality from diminishing returns and the rank
arithmetic for the mixed pools. The auxiliary construction, greedy
interpretation, sampling and structural application are written
proofs. A general construction at rank cost O(k) is still missing.
