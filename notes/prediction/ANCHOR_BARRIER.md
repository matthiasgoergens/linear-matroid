# Exactly how many labels must a duel inspect with prescribed anchors?

[A directed cut](DUEL_CUT.md) gives linear comparison duels for small maximum cuts or large median cuts. Greedy joint extensions expose the paired case.

[Adaptive interpolation](SPAN_SLOTS.md) achieves O(m log(m+1)) comparisons
at the minimum anchor count for every matroid.

Given two candidate bases at exchange distance d > 2k, rule out at
least one as being within k exchanges of the true minimum basis.
Contract their intersection and restrict to their union as in
[local completion](LOCAL_LIST.md). The remaining bases A and X
are disjoint, each of size d. Fix anchors Y ⊆ A and forbid comparisons
touching Z = A−Y. Only weight comparisons cost anything.

**Theorem.** The least universally sufficient number of prescribed
anchors is m = 2k+1. At exactly this number, over matroids representable
over a field, the worst-case costs are

* Θ(m²) outsiders from X in a pool chosen before prices are known,
  even if comparisons on the pool and anchors are adaptive,
* Θ(m³) questions when all comparisons are chosen in one round.

The lower bounds hold over the binary field. The upper bounds need
no supplied representation. For arbitrary matroids the corresponding
upper bounds are D and mD + binom(m,2), with D = binom(2m,m)−1.
The bounds concern exact deterministic tests. The cubic lower
bound also holds in expectation with constant factors for randomised
one-round tests with error at most 1/3 on every promised input.

This strengthens the [coloured pool result](PROBE_POOL.md) in one
respect. Its lower bound concerned preserving an auxiliary optimum.
Here the output can be a **single bit**. [Translation matchings](SHIFT_POOL.md) also force
nearly quadratic pools with more prescribed anchors, including 4k+1.
Free choice of anchors and comparisons touching Z remain outside
these lower bounds. The earlier adaptive algorithm using 4k+1 anchors still
needs only O((k+1) log(2+k)) comparisons.

## Two scans and a single ambiguous anchor

Put U = M/Z and V = M*/Z. Both have rank m and basis Y. Given the
order on Y ∪ P, with P ⊆ X the pool, scan U forward and V backward,
restricting each to these labels. Let u,v count the outsiders taken.

These are exactly the minimum possible errors of A and X respectively,
allowing **separate completions** of the seen order. For A apply
[local completion](LOCAL_LIST.md). For X apply it in the reversed dual
with candidate A, the complement of X. In particular if m ≤ 2k put
at most k anchors first, then all outsiders, then the at most k
remaining anchors. Both counts are at most k, even with P = X.

For m = 2k+1 there is a precise unweighted test for insufficiency of P.
Choose y in Y, divide Y−y into L and R of size k each, and partition
P into S and T arbitrarily. The pool is insufficient **if and only if**
some such choice satisfies

    y outside cl_U(L ∪ S),       y outside cl_V(R ∪ T).          (1)

Indeed order the five groups as L, S, y, T, R. The first scan takes
L and y, the reverse scan R and y. Both counts are at most k.

Conversely suppose an order gives both counts at most k. Each scan
takes at least k+1 anchors, so some y wins both. If y has fewer than
k anchors before it, move enough later forward-winning anchors to
immediately before it to make exactly k. This preserves its forward
win since all earlier labels are spanned by earlier winners and
the whole forward winner set is independent. Its reverse test only
gets easier. If it has too many before it, do the same in reverse.
The resulting predecessors and successors give (1).

## Hitting the necessary comparisons

For the upper bound we can even drop the balancing constraint in
(1). For any U-flat F and V-flat G whose union covers Y−y but
misses y, some outsider must escape both. Otherwise order all
remaining labels in F before y and the rest after it. Then y wins
in both scans. This is impossible with the entire X available.
A forward win after contracting Z remains a win when releasing Z,
and so does a reversed dual win. Put Z anywhere in the common full
order to contradict complementary greedy bases.

Use [rectangle preservation](../batches/RECTANGLE_SPAN.md) on
diagonal edges (x,x) for outsiders x in the two matroids. Keep at
most D outsiders, or m² over a field, hitting all such rectangles.
In the latter case one can keep a basis of the span of the outer
products of paired columns. In either case search by ranks alone
suffices. Compare every pair of anchors and every anchor against
each retained outsider.

In fact the outsider set may differ per anchor if it hits the
rectangles for that y. If two completions gave A and X respectively
at most k errors, the forward scan on the first full X and reverse
scan on the second would share a winning anchor y. Take the closures
of their respective predecessors. Every other anchor and every
outsider compared to y belongs to at least one of those closures,
since the relevant comparison agrees. Neither contains y. This
contradicts the hitting condition. No comparisons between outsiders
are needed. Unweighted enumeration can find which candidate to drop.

## A binary family forcing individual questions

Partition Y into L,R,C of sizes h,h,m−2h where h = floor(m/3) and
k ≥ 1. Here L and R are fixed coordinate blocks. Write l,r,c for
their three indicator vectors, and eᵢ for coordinate units. Give
each outsider x a column pair (uₓ,vₓ) over the binary field.

| Outsider | uₓ | vₓ |
|---|---|---|
| One grid cell per (a,b) in L × R | eₐ | e_b |
| One per j in L ∪ R | eⱼ | eⱼ |
| One per j in C | l + eⱼ | eⱼ |
| One extra | l | r + c |

There are d = h²+m+1 outsiders. With U₀ and V₀ the two column
matrices we have U₀ V₀ᵀ = I. The grid contributes l rᵀ and the
middle block adds l cᵀ beyond the diagonal. The extra cancels both.

Realise these two arrays as U and V in a single binary matroid.
Use A as the identity, with Y first. For X take the square matrix
W whose first m rows are U₀ and whose remaining rows form a basis
of the left kernel of V₀ᵀ. The product W V₀ᵀ is the first m
identity columns, so W is invertible and the first m rows of its
inverse transpose are V₀. The dual represented with A as identity
has precisely this inverse transpose for X. Contracting Z in both
representations gives the required arrays.

**Every grid cell x = (a,b) must be compared to every i in C.**
In U use the linear form with coefficients eₐ + eᵢ, and in V use
e_b + eᵢ. Both read one at anchor i and at x. No other label of
Y ∪ X has two ones. On a middle column j the readings are
1+[i=j] and [i=j] modulo two. The extra column has second reading
zero. The remaining cases follow immediately from the table.

Divide Y−i into k earlier anchors including b and k later anchors
including a. Put all outsiders except x with first reading zero
just after the earlier anchors and all remaining outsiders except x
just before the later anchors. In the middle place the adjacent
pair i,x in either order.

* With i first the forward scan takes the earlier k anchors and i,
  since the first form vanishes on all its predecessors.
* With x first the reverse scan takes the later k anchors and i
  using the second form.

Complete the first order with Z at the beginning and the second
with Z at the end. The first is within k of A, the second within
k of X. These balls are disjoint. Of **all permitted comparisons**
only the pair i,x differs. This forces h² outsiders even with
adaptive comparisons confined to a fixed pool. It forces h²|C|
questions in a deterministic nonadaptive test. With common coins
on the two inputs a randomised test must ask this question with
probability at least 1/3, since otherwise its two error probabilities
sum to more than 2/3. In one round the question distribution is
input independent, so we can sum these requirements.

## A variant forcing (k+1)² outsiders

Split Y into S of size k+1 and T of size k, with t the indicator of T.
For each i in S make a group of k+1 outsiders. The first column of
each is eᵢ. The second columns are all eⱼ for j in T and one eᵢ+t.
Include also one diagonal pair (eⱼ,eⱼ) per j in T. Each group
contributes just eᵢ eᵢᵀ to the product, so the same realisation works.

For each group member x use the first form eᵢ. For the exceptional
member use second form eᵢ, and for the member indexed by j use
eᵢ+eⱼ. Once again i and x are the only two labels read as one by
both forms. Use T as earlier anchors and S−i as later anchors.
The adjacent-swap argument forces every group member.

## Checks

[Lean](../../LinearMatroid/AnchorBarrier.lean) verifies extension of
blocked masks, the rectangle escape and exclusion arguments given
full-order incompatibility, overlap and balancing arithmetic, the
binary product coefficients and necessity of the distinguishing
question. The dual interpretation, construction of W, order arguments
and randomised bound are written proofs.

[The check](../../scripts/check_anchor_barrier.py) compares (1) with
exhaustive scans on 1,568 pools and 195,916 orders and constructs
actual binary matrices for k = 1 through 12. It checks both completed
greedy bases for every claimed forced comparison.
