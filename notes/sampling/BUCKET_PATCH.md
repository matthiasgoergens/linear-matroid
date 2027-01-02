# Hidden comparisons across price cuts are almost free

[More insertion witnesses](DEEP_VICTIMS.md) allow expected rank 0.289 times the pool size in the single-witness consequence.

The [outward rounding argument](OUTWARD_CUTS.md) needed its rejection
rule to work without knowing the exact boundary of a group prefix.
We can remove this qualification. In fact the pool may now be an
**arbitrary subset**, and a witness may assume the answers to any
number of extra comparisons crossing a bounded number of hidden
price cuts. Neither the cuts nor the questions need be specified.

There is also a sharp local measure of how much such information can
improve the score. We prove it first. Only weight comparisons cost
anything. Use strict cheap-first orders throughout.

## The best certified pool has an additive score

Given a comparison transcript P on a matroid M, a certificate is a
subset X and a matroid Q on X such that on every extension of P,

    G(M) ∩ X ⊆ G(Q).

Both greedy answers use the same prices. So a loser in Q loses in M.
We can maximise the following score by exhaustive unweighted search

    V(P) = max [ a |X| − b rank(Q) ],       0 ≤ a ≤ b.

The empty pool scores zero. The whole ground with Q = M is also legal.
The prediction score uses (a,b) = (1,2). For sampling use
(a,b) = (1.87 · 0.273 + 1/4000, 1.87).

Suppose P orders buckets B₁,…,Bₘ from cheap to dear, with arbitrary
comparisons inside them. Let Mᵢ be the restriction to Bᵢ after
contracting every earlier bucket, and Pᵢ the internal comparisons.
Then **V(P) is exactly the sum of the local scores on (Mᵢ,Pᵢ)**.

Indeed split X by buckets and similarly contract all earlier pieces
of X in Q before restricting to the current piece. These local ranks
sum to rank(Q) by telescoping. Any local extension can be completed
by concatenating legal orders of the other buckets. Both greedy tests
are unchanged at each local label, so each local certificate is sound.
Conversely take the union of the local pools and the direct sum of
their auxiliary matroids. This proves both inequalities. It extends
[ordered bucket retention](../adaptive-tests/BUCKET_RETENTION.md) to
arbitrary internal comparisons and arbitrary auxiliary matroids.

## What extra comparisons are worth

Let H consist of true but unreported comparisons. Mark each bucket
containing both ends of at least one comparison in H. Write nᵢ,rᵢ
for the size and rank of the local minor. Then

    0 ≤ V(P + H) − V(P)
      ≤ Σ over marked i of min(a(nᵢ−rᵢ), (b−a)rᵢ).             (1)

Cross-bucket comparisons were already known. In a marked bucket a
certificate of size x and rank k has x−k ≤ nᵢ−rᵢ because each order
has at least x−k losers there. Its score is at most a(nᵢ−rᵢ).
Subtract the better of zero and a nᵢ−b rᵢ. Additivity gives (1).

**Sharp even for one hidden cut.** In a uniform matroid on n labels
of rank r, without comparisons, put X first. Every certificate needs
k ≥ min(x,r), so the public score is precisely max(0,an−br).
Disclosing the cheapest r labels lets us use all remaining labels
as loops. This attains the upper bound on the difference.

There is also a direct way to salvage a *particular* witness (X,Q)
for P + H. Drop all marked buckets from X and restrict Q accordingly.
For any public extension replace the internal orders of the marked
buckets by their true orders. The result respects P + H. Each label
in a clean bucket has exactly the same cheaper set before and after
the change. Its global win therefore transfers to the patched order,
then to Q, then back to the original order on Q. Restricting Q to
the smaller pool preserves that win. Importantly we never need to
identify which buckets to drop in the algorithm.

## A linear comparison simulation

In the actual order a cut means a gap between consecutive labels.
Let h be the fewest gaps meeting all the intervals of H, where a
comparison meets a gap if its endpoints lie on opposite sides.
Equivalently h is the largest number of comparisons in H with
pairwise disjoint sets of intervening gaps. Take the rightmost gap
of the interval ending first, remove the intervals hit and repeat.
The intervals chosen as witnesses are disjoint.

Start from any transcript T. Use balanced multiselection on the
**whole ground** to get m consecutive buckets, each of size at most
⌈n/m⌉, keeping T. This takes O(n log₂(2m)) comparisons by recursively
selecting middle boundaries. Call the refined transcript P. Do not
even ask which labels occur in H. At most h buckets are marked, since
each marked bucket has a stabbing gap strictly inside it. Therefore

    V(P) ≥ V(T + H) − a h ⌈n/m⌉.                              (2)

Here we used monotonicity under adding the grid before applying (1).
For m ≥ n simply sort, with no loss. The same grid works for *all*
choices of H and coefficients simultaneously. In particular, for
bounded expected h we get arbitrarily small additive error εn in
linear comparisons for fixed coefficients. Choose m a large enough
constant, using ⌈n/m⌉ ≤ 2n/m when m ≤ n.

For the original group question put into H all comparisons from
each group's hidden prefix to its complement in that group. One
global gap per nontrivial group stabs all these comparisons. The
proof allows overlapping groups as well. It even allows a bounded
expected number of arbitrary hidden pivots compared against every
label, since the gaps on either side of a pivot cover its star.

## Consequence for the general conjecture

On each instance presented as two bases of size r, suppose an
expected linear preparation leaves T. In hindsight allow H with
bounded expected h. Suppose there is a certificate for T + H with

    x = E|X| ≥ r,       k = E rank(Q) ≤ 0.273 x.

There is no requirement that X be described by the comparisons H.
This would suffice for expected linear comparisons on all matroids.

* For prediction the expected hidden score is at least x−2k ≥ 0.454r.
  Maximise the public prediction score after the grid. Predict the
  complement of its pool. The Hamming error is at most r minus its
  score because every miss wins in the auxiliary matroid. By (2)
  this gives expected error at most 0.273 · 2r plus arbitrarily
  little times r. [Shared padding](../structure/SHARED_PADDING.md)
  gives the prediction hypothesis of [matched sampling](MATCHED_RATES.md).
* For sampling the expected hidden score is at least x/4000.
  Make the expected grid loss at most r/8000 and maximise the
  public sampling score separately. The returned certificate is
  sound on every extension, including when the grid loss is large.
  Matched sampling on it gives at least r/8000 expected certified
  losers in excess of the paid sample size. As in the
  [variable pool reduction](OUTWARD_CUTS.md), this shrinks expected
  recursive volume by at least one part in 32000.

The two hidden score bounds alone suffice, even from different
preparations and witnesses. With a separate predictor, the second
bound can be any positive constant times r. What remains open is
getting such scores on all two-base inputs. If T is empty, hidden
cuts alone cannot work universally. For disjoint parallel pairs
ordered consecutively, all pairs except at most h lie entirely
between stabbing gaps. Even disclosing the gaps leaves both orders
possible in each intact pair. Its best score is zero for both
coefficient choices, by the uniform calculation and additivity
across the ordered intervals (within an interval put the pool
first in every intact pair). Only the split pairs can contribute.

[Lean](../../LinearMatroid/BucketPatch.lean) checks that patching
gives a strict order, that individual marginal tests transfer under
arbitrary hidden arcs meeting the marking condition, and the two
score inequalities. Additivity, multiselection and the recursive
consequence are written proofs.
