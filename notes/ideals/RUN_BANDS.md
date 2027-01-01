# Group long runs by the number of scale reductions

For a matroid presented by upper quotas on ordered rows, let R be
the total number of runs of ones over the n columns. The
[batch algorithm](RUN_BATCH.md) gives the following improved bound
on expected comparisons for exact minimum basis selection on every
order, with public ties and free unweighted work. Put N = 4(n+R)+1.

    O(n log₂(2 + R/n + k(N))).

Here k is the diagonal of the explicit iteration hierarchy below.
It is unbounded but grows more slowly than any fixed level of the
hierarchy. In particular the previous log* N inside the logarithm
can be replaced by a function growing strictly more slowly. Linear
total variation alone still does not give a linear bound by this proof.

The trick is to spend extra comparisons on **long** runs. When the
smaller child of an owner is small, the old proof billed all endpoints
in that child, including those of irrelevant runs. On a long path this
could happen repeatedly. Sort endpoints separately by length band.
Now even an irrelevant endpoint can be billed only when the path
passes its own band. Short runs can use the old dyadic cells cheaply.

## Scales

Let A = 2^64. Use bit length h₀(w) = ⌈log₂(w+1)⌉, including h₀(0)=0.
For i ≥ 0 define hᵢ₊₁(w) to be the number of steps to reach at most A
by repeatedly replacing t by hᵢ(t)⁴. Thus it is zero for w ≤ A.
Let k(N) be the first i with hᵢ(N) ≤ 1.

All heights are nondecreasing in w and bounded by bit length.
Indeed for t > A even h₀(t)⁴ ≤ t/2, by checking successive powers
of two. Thus each iteration takes at most bit length many steps.
The maps also decrease weakly with i by monotonicity of iteration
counts in the step function. For w > A and u = hᵢ(w),

    hᵢ₊₁(w) = 1 + hᵢ₊₁(u⁴) ≤ 1 + h₀(u⁴).

If u ≤ 2^16 the left side is one. Above that threshold the right
side is at most u/2. Hence k exists and for every fixed j,

    k(N) ≤ j + O(1 + log₂(1 + hⱼ(N))).

Every fixed height is unbounded by induction, since any fixed
number of compositions of an unbounded nondecreasing step function
is unbounded. This proves the growth claims, using h₁(N) = O(1+log* N).
For the latter, two iterations of the fourth power of bit length
give O((1+log₂ log₂ t)⁴) ≤ log₂ t above a fixed threshold.

## Public lists and the actual bill

Use the [run grouping problem and Cartesian tree](RUN_PRICES.md#four-public-lists-per-run)
on f rows and at most R runs. There is one token per row plus one
per endpoint. Assume total mass W ≤ N. Let B ≥ 2 be chunk capacity.
Retain both global endpoint lists and both dyadic cell lists.
For each i from 1 through k(N), also list runs separately by
**band** hᵢ(d), where d is the actual inclusive run length.
Within each band make two lists, sorted by left and by right endpoint.
Chunk each list separately. This costs O((1+k(N))BR) pair requests.

For every priority order we can assign one chunk per run so that
the number of occupied (owner, chunk) pairs is at most

    O(f + W (1 + log₂ B + k(N))/B).                         (1)

As before, assignments can be restricted to any subset afterwards.
Write w for the owner's subtree mass and s for its smaller child
mass. Every owned run has d ≤ w. For endpoint lists take the endpoint
on the smaller side, breaking a tie publicly. It lies in that child
or at the owner. A contiguous segment of a list costs at most two
rounding units plus its length divided by B.

* **s ≤ max(A,B²).** Use the global endpoint list. Round at most
  twice per owner. Bill all corresponding endpoint tokens in the
  smaller child and at the owner, divided by B. Each token is at
  its own node once. Along its path the positive smaller child
  masses containing it decrease at least by half from one such
  charge to the next. Hence O(1+log₂ B) bills per token here.
* **Otherwise**, take the first i ≥ 0 with s > hᵢ(w)⁴. This exists
  by the choice of k. If i = 0 use dyadic cells for every owned
  run. If i > 0 use dyadic cells only for short runs d < s.
  The [common point argument](RUN_PRICES.md#four-public-lists-per-run)
  costs O(R/B) for lengths over all cell lists combined, since the
  regions for different owners on one sorted side are disjoint.
  There are O(h₀(w)) rounding units at i = 0 and O(h₀(s)) for
  short runs at i > 0, counting constantly many cells per length
  scale through the owner.
* **Long runs at i > 0.** Use the level-i band lists. Round for
  at most 1+hᵢ(w) bands. Within each used band bill the corresponding
  endpoint tokens in the smaller child and at the owner, divided by
  B. For a billed token from a run of length e, some owned run of
  length d ≥ s uses this band. Therefore

      hᵢ(s) ≤ hᵢ(e) = hᵢ(d) ≤ hᵢ(w),    hᵢ(s) < hᵢ(w).

  Strict decrease follows from s ≤ hᵢ₋₁(w)⁴ by minimality of i.
  For each fixed token and i, these intervals of heights can touch
  only at their ends, since the next charged subtree lies inside
  the previous smaller child. All contain the same hᵢ(e), so there
  are **at most two**. A bill at the token's own node is terminal.

Finally, at every node above the small cutoff all rounding together
costs O(s^(1/4)), by the choice of i and the bit length bound for
short runs. Distribute it over the s smaller-child tokens. The sum
of O(s^(−3/4)) per token is geometric, starting from the smallest
charged s > B², hence O(1/B). This proves (1).

## Comparison bound

In the [ordered rows construction](RUN_BATCH.md#ordered-rows) use
K = 2 + R/n + k(N), Q = 2 + K n/v + v/m and B = ⌈C Q⁴⌉ at every
call on v labels with m keys. As there, f ≤ 1 + 2R/B and the
intersection runs number at most R, so W ≤ N. The new pair count
is still v times a polynomial in Q. Since R ≤ vQ and k(N) ≤ Q,
(1) plus boundary rounding is O(1 + v(1+log₂ C)/(C Q²)).
As m ≥ v/Q this meets the public graph test with a sufficiently
large absolute C and constant sorting cutoff. Its recursive cost
bound gives the stated result. No priorities are computed.

[Lean](../../LinearMatroid/RunBands.lean) checks the two-bill lemma,
the band inequalities and the smaller-child arithmetic. The hierarchy,
tree summation and transfer to comparisons are written proofs.
