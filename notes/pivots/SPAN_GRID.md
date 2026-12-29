# Exact bucket slices without locating the losers

[Splitting at flats](../general/FLAT_SPLIT.md) allows different stopping depths for different components while keeping the one-sided span test.

Suppose a sorted list of pivots is available. We want to break a
matroid problem into independent problems between consecutive pivots.
A loser may have a huge number of possible addresses. When cheaper
buckets already span it we can forget its address altogether.

**Theorem (written proof).** There are k ordered buckets, with a test
of b(x) ≤ j costing at most one comparison. The bucket function b
is nondecreasing in the true strict order. All addresses are known
except on a public set F of f holes. Preparing this grid is charged
separately. For each bucket contract earlier buckets and restrict to
this bucket. Let c count the connected components of these slices
having **positive rank and consisting entirely of holes**.

In deterministic

    O(f + c ceil(log₂ k))

additional comparisons we can return all slice nonloops with their
exact buckets, together with the corresponding slice minors. Every
other label is certified out. In particular c ≤ min(f,rank). The
bound is pointwise and requires no estimate of c. Reversing the grid
in the dual gives the analogous bound with positive corank, certifying
coloops in. Interleaving the two procedures lets us use the smaller
charge. Unweighted computation can be exponential.

In contrast to [filling holes](GAP_REPLAY.md#1-fill-holes-in-a-known-ordered-partition),
there is **no additive term for the number of buckets**, even for
arbitrarily many known labels. A single marked hole per anchored
component of the hole graph suffices, regardless of how many different
known neighbours it has. And no lower bound on component size is
needed. With no holes the work is free.

## 1. A search that uses just the information in the result

Put t(x) equal to the least j such that the labels through bucket j
span x, with 0 for loops and buckets numbered from 1. The procedure
also returns all t(x). For any prefix code for the possible t vectors
on the holes it takes O(f + length of the true codeword) comparisons.
This is the [first spanning time search](../general/SPAN_FORECAST.md)
with a fixed grid, so we dispense with the insertion tree entirely.

Start with all known labels settled. At every pending hole keep
bounds a(x) < b(x) ≤ h(x), initially 0 and k. Pick a pending hole
x with minimum a(x). Discard x if settled labels through a(x) span
it. Otherwise probe as follows, keeping a single weighted population
of proposals for the whole run. Initial weights are two to the
negative code length.

* Delete proposals with t(x) outside (a(x),h(x)]. Choose the first
  forecast z reaching cumulative mass 7/8 of the remaining total.
  Compare b(x) to z with at most two threshold tests.
* If equal, settle x at z.
* If smaller, set h(x) to z−1 and delete forecasts t(x) ≥ z.
* If larger, set a(x) to z and quadruple the weight of forecasts
  t(x) > z. Keep the others too.

Every discarded label is spanned by strictly earlier settled ones.
At a minimum lower bound, the settled prefix therefore spans the full
prefix through that bound. No pending label can be in it. Hence at a
probe we know a(x) < t(x) ≤ b(x) ≤ h(x), and the true record survives.
A right miss without a boost to that record forces a discard at the
next visit, since t(x) ≤ z. This works even for any fixed forecasts
between t(x) and b(x), inclusive.

If L and R count left and right misses in any finite run prefix and
B counts true boosts, then R ≤ B+f. For true code length D,

    2^(−D) 4^B ≤ total weight ≤ (7/8)^L 2^R.

Thus B + floor(L/6) ≤ D+f, giving termination and the claimed cost.

At completion the settled set gives the true span at every cut, so
we know t everywhere. Moreover **all nonloops of all slices are
already settled**. They are exactly the settled labels with t(x)=b(x).
No final comparisons are needed. For the minor in bucket j we can
contract just the settled labels strictly before j, since they span
the whole earlier prefix and this equality of closures persists on
adjoining any subset. Greedy on the returned minors gives the original
optimum. The output itself recovers t by scanning the nonloops.

Consequently under any known prior the expected cost of this output
is between H(t on F) and O(f + H(t on F)), conditioning on public
information. Use a rounded information code with a fallback branch
for off-support vectors. The lower bound is the binary tree entropy
bound, even for always correct randomised trees.

## 2. Coding the times using only holes

Choose a basis minimising total bucket number. Send its intersection
with F in f bits. The decoder completes this to a basis minimising
total bucket number on known labels with that intersection fixed.
The hidden contribution is fixed, so this public completion G is
globally optimal too. All fundamental arcs from G to its complement
go weakly forward in bucket order. Within each bucket the induced
graph components are exactly the slice components by
[projection](../general/SEAL.md#1-describe-the-hidden-partition).

On the holes alone take all arcs whose endpoints share a bucket.
Send unary vertex degrees of a spanning forest of this graph in
at most 3f bits. Decode by choosing any acyclic realisation in the
full fundamental graph **induced on the holes**. Indeed, the sum
over its arcs of target bucket minus source bucket is fixed by the
degrees, since the two sides are known. This sum was zero and all
terms are nonnegative. Every decoded edge therefore stays inside an
original hole component. Edge count and acyclicity force exactly
those components. This is the [forest certificate](../../LinearMatroid/SealForest.lean).

A hole component may touch known vertices in its slice. In each
such component mark one hole having an internal known neighbour,
with one f-bit mask in total. We never name the neighbour.

* For a marked basis label take the **minimum** bucket among all
  its known fundamental neighbours.
* For a marked nonbasis label take the **maximum** instead.

Weak forward orientation gives the inequality in the required
direction and the promised equal neighbour gives equality. Thus
the entire hole component gets its address for free, even when one
full slice component has split into many hole components.

Every unmarked component is a whole slice component. It has positive
rank exactly when it meets G. Give one bucket number in fixed width
for each such component in public order. The remaining components are
isolated slice loops. They need no address. The decoder now has every
basis address. At every cut the corresponding basis prefix spans the
full prefix by bucket optimality, so all t values follow. This costs
at most 5f + c ceil(log₂ k) bits. The decoder knows c before reading
the addresses.

## 3. What this buys and what remains

* Any number of anchored components and slice loops can be handled
  for O(f) if only O(f/log₂ k) wholly unknown positive-rank components
  remain for k ≥ 2. This includes arbitrarily large grids with c=0.
* In particular a chain of flats at k prescribed thresholds costs
  O(n + r log₂ k) without initial addresses. With k ≥ 2 this is sharp
  for unrestricted bucket assignments on loopless matroids in the
  threshold model. Put the complement of a fixed basis in the last
  bucket. Each of the k^r assignments on the basis is recovered from
  its times. On the all-last input each label could move alone to
  the first bucket and change the profile, so all must be touched.
* On the [local record](../prediction/LOCAL_RECORD.md) with price a,
  after grid preparation costing expected P, let q count **all**
  singleton slice components. The returned minors determine those
  q memberships in either orientation. Thus

      E q ≤ O(a) (P + E f + ceil(log₂ k) E min(c,c*)),

  with c* the positive-corank count. More generally include any
  further memberships settled by solving returned minors and add
  those comparison costs inside the parentheses. No condition on
  grid height or the rate at size log₂ k enters this inequality.

The profile can still reveal far too much. With disjoint rank-one
pairs, put one element of each pair in an arbitrary earlier bucket
and its mate in the last. Membership is fixed while first spanning
times can encode an independent address per pair. This explains why
one should choose carefully which cuts to resolve.

[Lean](../../LinearMatroid/SpanGrid.lean) checks the cut and extension
lemmas, the nonloop test, delayed discard and the extremum argument.
The vote and coding constructions remain written proofs. The
[checker](../../scripts/check_span_grid.py) exhausts small unanchored
grids with ties and empty buckets.
A [second checker](../../scripts/check_grid_anchors.py) tests the
coding step after forest recovery on every set of holes through four
labels and three buckets. It uses different tie breaks for the
encoder and decoder, so the known part of the basis can change.
