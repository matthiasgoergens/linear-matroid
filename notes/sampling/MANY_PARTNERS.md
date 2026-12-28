# Stable filters withstand deletion of any linear number of pairs

[Testing a survivor proposal](SAMPLED_PARTNERS.md) uses a constant
number of unweighted sample bases. One list of masks works for all
proposed sets and orders with small empirical errors.

[Four partners](FOUR_PARTNERS.md) uses a graph inequality that is
sharp on small stars. Matroid contraction gets past that barrier.
We can pack **any fixed number** of nearly perfect matchings if the
filters are sufficiently stable. In particular one may delete any
O(n) edges, even chosen with both price orders in hand, and still
match all but o(n) disagreements. No sample rank assumption is needed.

The trick is to find the labels needing a partner **before tossing
their potential partners' coins**. We can then charge the isolation
probability of each such label to mistakes of the filters.

## Notation and result

Use two strict orders P,Q on one matroid, minimising. Each order i
has a proposed survivor set Zᵢ. On an independent fair half S let
Kᵢ(S) contain every label raising rank over its cheaper sampled
predecessors. Separate the two kinds of error.

    mᵢ = E |Zᵢ − Kᵢ(S)|,    fᵢ = E |Kᵢ(S) − Zᵢ|.
    X = Zₚ − Zᵩ,   Y = Zᵩ − Zₚ,   W = Zₚ ∩ Zᵩ.

Write x,y for the sizes of X,Y. Use exactly the
[graph H](FOUR_PARTNERS.md#statement) on X,Y. A witness for uv is
a restriction within X ∪ Y ∪ W where u wins only in P, v wins only
in Q, u can be exchanged for v at the P basis, and the orders put
their respective winners first in this pair.

For every integer t ≥ 1 we can pack t edge-disjoint matchings in H
of average size at least

    y − mᵩ − 2^(t−1) (fₚ + fᵩ).                              (1)

The sizes can differ by at most one. The asymmetry comes from
asking for exchange feasibility on the P side. Also
x − mₚ + fₚ = y − mᵩ + fᵩ since the two sampled ranks agree.
Thus if all four errors are o(n), (1) misses o(n) on either side
even for a suitable t growing to infinity.

## Before tossing the coins on A

Fix an arbitrary cut A ⊆ X, B ⊆ Y, with sizes a,b. Put
T = S ∩ (X ∪ Y ∪ W). Write G and J for the P and Q greedy bases
on T. Each scan misses at most mᵢ/2 marks in expectation and takes
at most fᵢ/2 unmarked winners in expectation. On S these are
equalities because the pass test ignores its own coin. Restricting
to T preserves every marked winner and cannot increase rank.

Reveal T outside A. Contract C = T − (A ∪ B) and scan T ∩ B
in order Q. Call the winners R. They depend on **none** of the
coins on A. We have

    2 E |R| ≥ b − (x−a) − mᵩ.                                (2)

Indeed r(T − A) counts at least the J winners in B and W.
Subtract r(C) ≤ |T ∩ W| + |T ∩ (X − A)|. The total shortfall on
the sampled B and W labels is bounded by the missed Q marks.

## After tossing the coins on A

Now enlarge C to

    D = C ∪ (G ∩ B) ∪ (J ∩ A).

Contract D and scan all of T in order Q. Call these winners R'.
They were winners in J since contraction adds predecessors. None
are in A since all J winners there were contracted. Therefore they
are in B and also belong to R by removing predecessors. Moreover

    |R| − |R'| = r(T − A) − r(C) − r(T) + r(D)
               ≤ |G ∩ B| + |J ∩ A|.                           (3)

Every v in R' has a neighbour in T ∩ A. Indeed v is outside G
since all G winners in B were contracted. Consider its fundamental
circuit at G in the **original restriction T**. Some member u of
the support must be outside D and later than v in Q, or the
contracted Q scan would reject v. All such members are in A
because G ∩ B is contracted. And u loses in J since J ∩ A is
contracted. This is a feasible exchange in T, and P puts u first
by optimality. Thus uv belongs to H. We never have to lift an
exchange through a contraction.

## The isolation inequality

Let h(v) count v's neighbours in A in the full witness graph H.
Conditional on the first reveal, each v in R has probability
2^(−h(v)) of seeing none of them sampled. Each such v disappears
from R'. Summing and using (3) gives

    2 E Σ_{v ∈ R} 2^(−h(v)) ≤ fₚ + fᵩ.                        (4)

In particular 2 E |R ∩ {h < t}| ≤ 2^(t−1)(fₚ + fᵩ).
Since R contains only sampled labels, twice the expected number
of its high-degree members is at most the number of high-degree
labels in B. By (2) at least

    b − (x−a) − mᵩ − 2^(t−1)(fₚ + fᵩ)

labels of B each have at least t neighbours in A. Multiply by t
to bound the edges of this cut. Adding t(x−a) + t(y−b) gives
t times (1). The [integral flow and colouring argument](FOUR_PARTNERS.md#combining-cuts)
with capacity t finishes the proof.

## What changes for comparison strategies?

If removing s vertices leaves at most l edges then

    y ≤ s + l/t + mᵩ + 2^(t−1)(fₚ + fᵩ).                     (5)

In fact, after deleting any l edges, one matching still has size
at least (1) minus l/t, by averaging over the packing. A constant
times n edges now costs o(n) when the filter errors are o(n), by
letting t grow slowly. All claims also hold in expectation with
a single t chosen from mean errors.

At the [limiting paid endpoint](FOUR_PARTNERS.md#what-a-hard-prior-would-have-to-hide)
the posterior pair has mean y = n/4 − o(n) and mean errors o(n).
Consequently **even after ignoring an arbitrary linear number of
edges**, every vertex cover of the surviving witnesses must have
expected size at least n/4 − o(n). For instance, a preparation
leaving a graph covered by 0.24n labels except for 1000n edges
would exclude this endpoint. The four-matching bound could not
absorb that exception.

This gives a test for a proposed linear-comparison preparation.
The graph itself depends on both orders. Constructing a preparation
that passes the test on arbitrary matroids remains open, as does
handling the other critical densities.

## Checks

[ManyPartners.lean](../../LinearMatroid/ManyPartners.lean) proves the
support witness and the contraction loss bound given the indicated
mask and support hypotheses. The expectation and packing steps are
written proofs. Run `python3 -B scripts/check_many_partners.py` for all
rectangles and masks on 1,946 binary matrix and order pairs.
