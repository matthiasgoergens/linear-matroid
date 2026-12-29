# Charge split depths to rank by following the first spanning prefix

[Distinct winners](FLAT_SUPPORT.md) replace the value by the number of positive greedy increments plus a separate code for the answer, allowing arbitrary real submodular functions.

**Theorem (written proof).** On n labels of rank r, put s = min(r,n−r).
There is a deterministic exact minimum basis algorithm using

    O(n + s log₂(2 + log₂(s+1)))

weight comparisons in the worst case. In particular it is linear for
s = O(n/log log n). For q nonempty set minima or maxima on n keys,
q ≤ n, the same bound holds with q in place of s. More generally,
for a known normalised monotone integral submodular function of total
value r ≤ n, the bound holds with r in place of s for recovering all
greedy increments. All structural computation is free, including
enumerating hypothetical answers and orders. Break ties publicly.

[Sorted basis search](SPAN_FORECAST.md) pays r log r for ordering
the winners. [Forecasting gaps](GAP_FORECAST.md) instead pays log log n
per label, including every loser. The new step is to route a loser
through a binary search **as if it arrived when it was first spanned**.
That date can be far earlier than the key we can actually compare.

## 1. Split at flats

We prove the monotone integral version. Write f for the function and
say A spans x when f(A+x)=f(A). Span is monotone and transitive by
diminishing returns. Take out zero singletons for free. They have zero
marginal everywhere. Split additive components whenever possible.
For a matroid, f is rank. For minima it counts the sets touched.
The increments count how often each key wins. These counts recover
all minima by unweighted enumeration since any different assignment
with the same counts would tie the unique minimum sum of positions.

In a call on m labels make a chain as in [gap forecasting, §§2–3](GAP_FORECAST.md#2-a-message-chosen-after-the-chain-is-built).
Use the **root** cutoff L = ⌈log₂(2n+1)⌉. Put each chain member in
its own bucket, alternating with open gaps. Pad to 2^L buckets.
Let b(x) be the true bucket. A threshold test costs at most one
comparison. Write

    t(x) = least j such that {y : b(y) ≤ j} spans x.

Use one-based buckets. Let g be the greedy increment vector in the
true order. A positive key (g(x)>0) has t(x)=b(x). For all other
keys t(x) ≤ b(x). Every prefix in t is the closure of the corresponding
b-prefix. The two prefixes have equal f and equal g sum, so both
are tight, meaning f(A)=g(A).

The graph of g has an arc x → y for distinct labels if every tight
set containing y contains x. For a matroid use the ordinary fundamental
graph. As in [the graph lemma](GAP_FORECAST.md#1-the-graph-visible-from-an-answer),
arcs go forward in true order. They also go weakly forward in t.
A slice between nested tight sets A ⊆ B has function

    h(S) = f(A ∪ S) − f(A)     for S ⊆ B − A.

Its greedy increments in true order are g restricted to the slice:
intersect any true prefix with B and adjoin A, preserving tightness.
The same clipping argument shows the graph restricts to the induced
graph. Its weak components are the additive components of the slice,
computable without knowing g.

Start the binary bucket tree at the root. At each node separate
components. Stop a component of total value at most L, or at full
depth. Otherwise, for the middle cut z, find its labels with t ≤ z.
Recurse on the two slices. We call the resulting paths the stopped
paths. None of this requires ordering equal dates.

**Locality.** On one component at an internal cut z the t ≤ z labels
are exactly the closure, in its current function, of its b ≤ z labels.
Indeed at the full interval contract the earlier t-prefix. Adjoining
the b ≤ z labels of this interval then spans the whole prefix through
z. No b ≤ z label lies in a later interval. Conversely the prefix
through z is already closed. Restricting to one component preserves
the equality by additivity. This works even if the component contains
keys whose b lies beyond the whole interval. In particular every
nonempty t component has positive total value: a zero singleton in
the slice would already have been spanned at the preceding boundary.
Equivalently every date class has a positive key in each component.
For a zero key x at date j, the prefix of earlier dates plus x is
not tight, while the prefix through j is. Thus x has a predecessor
of the same date, necessarily positive since removing a zero key from
any tight set preserves tightness by monotonicity.

## 2. The stopped paths have a short code

In one call write i for the number of initial components and j for
the number of terminal components before any final filtering. Given
g the stopped paths cost

    O(m + (j−i) log₂(2+L)) bits.                              (1)

Use [one spanning forest](SPLIT_CODE.md#counting-transcripts) with
the L bits of t−1 in place of the ordinary addresses. For precision,
use potential m times their base-four reading plus true order position.
Arc costs are head minus tail potential. The first minimum spanning
forest is recovered from directed endpoint degrees in O(m) bits,
since every forest with those degrees has the same cost. Edges
internal to a binary prefix are cheaper than any leaving it, so the
forest spans every component in every prefix.

Mark just those forest edges separated by an **executed** split.
There are exactly j−i, since deleting these edges leaves one tree per
terminal. Send a bit per edge and only on marked edges send the split
depth. Send one seed bit per split component to propagate the split
along its tree, flipping just on edges cut now. At each depth there
are at most m/(L+1) such components if the call value is at most m.
For general calls of value R there are at most R/(L+1) instead, so
apply (1) only when R ≤ m. The last section handles R > m directly.
For R ≤ m include the answer in O(m) bits by unary counts. All fields
are self-delimiting or have known lengths as they are read. For example
the marks determine the number of depth fields, and we can pad seeds
to m. Thus we have a prefix code even when j varies.

## 3. Read a stopped path using comparisons to later keys

This is the obstacle to using the code. We cannot test t(x) ≤ z by
one comparison. Enumerate all distinct feasible stopped transcripts
and assign each weight 2^(−D) for its shortest code of length D above.
The total initial weight is at most one. This matters since the number
of marked edges depends on the order. Inconsistent transcripts can be discarded
after each completed split. Within a call maintain bounds

    a(x) < b(x) ≤ h(x),

initially 0 and 2^L. At a cut z of a current component let C be the
labels in it with h ≤ z. While there is a key with a < z outside the
span of C, choose such a key x of **smallest a** and probe it below.
Recompute C after each probe. When there is no such key, return the
span of C. Indeed every actual b ≤ z label is then spanned and all
of C is on that side. Locality proves that the answer is exact.

At every probe

    a(x) < t(x),       a(x) < z < h(x).                       (2)

For the first inequality, if t(x) ≤ a(x), all local keys with
b ≤ a(x) have smaller lower bound and are spanned by C. They span
x by locality at a(x), a contradiction. If a(x) precedes the
current interval, the inequality already holds. The last inequality
follows because x itself is outside the span of C.

Let W be total surviving mass. In the binary tree below this node
follow the child with larger mass of proposed stopped endpoints in
its subtree, until the mass strictly continuing below the reached
interval I=[l,u] is at most W/2. Initially every record must continue
at the current split. Thus the reached subtree has mass greater than
W/4. Test **b(x)** against the two boundaries of I, keeping all
resulting bound improvements.

* If b < l, discard the subtree. The true t cannot be there.
* If b > u, halve the subtree's weights. If this touches the truth,
  t ≤ u ≤ a after updating, so (2) precludes another probe of x.
* On a hit halve every weight except records strictly continuing
  inside I. If x is ever probed again, (2) and the new bounds imply
  l ≤ t ≤ u and l ≤ z' < u for the later cut z'. The true terminal
  contains t and cannot straddle that executed cut. By nesting of
  binary intervals it is a strict descendant of I. Hence this
  halving too can touch the truth only at the last probe of x.

Every probe leaves at most 7W/8. Even a repeated test giving no
new bound is affordable. The truth loses at most m bits total.
Thus the comparison cost is O(m plus the transcript description
length). This is a modification of [discounted search](SPLIT_CODE.md#discount-a-completed-path-once).
On a right miss discarding the subtree outright would be incorrect.
On a left miss the key being later than its span time is harmless.

## 4. Finishing and paying across calls

In a terminal of value v ≤ L with p keys, recover its ordered list
of positive increments by [the irreversible scan](../batches/HEAVY_EXTREMA.md#a-general-scan-lemma)
in O(p + v log₂(2+L)) comparisons. A mask of positive keys and their
permutation suffice for the list, and a position mask records their
jump times. Zero increments can never become positive later.

At a full-depth terminal of larger value, test each member for
b=t. Delete those arriving later. They have zero increment and
deleting them preserves the other increments. More precisely the
remaining problem at date d is the ordinary b-bucket problem with
its loops removed. Contracting earlier t dates has exactly the same
effect as contracting earlier b buckets because their closures agree.
Keys in bucket d with t<d would have been loops there. Different
terminal components remain additive after the deletions. Split into
components again. Finish small components as above and recurse on
the others with a fresh chain.

For matroids, the chain lemma bounds the total size of the recursive
children by m/8: their size exceeds L and they are ordinary gap
components. For general functions a component can have value greater
than its size. Finish **also** all components of size ≤ L at this
point by sorting in O(p log₂(2+L)) ≤ O(v log₂(2+L)) if v>L.
Only larger components of size and value both above L recurse.
The chain lemma uses O(m) bits for a matroid answer. For the general
case we explain below how to supply a linear budget too.

Each call starts with i components and ends with j. The values
v₁,…,vⱼ of the terminals sum to the call value R. Each is positive.
After deletion the continuing children of terminal k have total value
at most vₖ and are called separately on connected components.
Consequently **all** marked edges throughout the recursion below
this call, including its own, number at most

    (j−i) + Σₖ (vₖ−1) = R−i.

This proves the induction even on a long branch that retains all
the rank. The total value charged for terminal solves is at most
the original r. The total size of calls is O(n). For matroids R ≤ m
throughout. This gives O(n + r log₂(2+L)). Replace L by O(log(2+r))
inside this bound by separating r ≤ √n, when the second term is
O(n), from r > √n. Reverse order and dualise when useful.

### Calls with large local value

For monotone integral functions of root value r ≤ n there is a
simple way to avoid paying the same large value on many visits.
Whenever R > m, use the [general deterministic solver](GAP_FORECAST.md)
directly and make no further calls. The answer has a composition
code of O(m+R) bits by unary counts. The comparison cost is then
O(R log₂(2+L)), charged as a terminal solve. In all other calls R ≤ m,
so the answer mask or unary code costs O(m), the chain construction
with a sufficiently large absolute constant still leaves at most
m/8 keys in large gap components, and the seed bound in (1) applies.
This proves the claimed set and function bounds.

## Scope and checks

Balanced rank still costs O(n log log n) deterministically here.
The [general expected bound](FUTURE_TREES.md) is smaller in that
regime. No deterministic linear bound on n arbitrary set maxima
on n keys follows from the asymmetric result alone.

[Lean](../../LinearMatroid/FlatSplit.lean) checks the local span test,
minimum lower bound invariant, final discount conditions, mass
arithmetic and component budget arithmetic. The graph code, recursion
and composition of the comparisons are written proofs.
[The checker](../../scripts/check_flat_split.py) exercises the stopped
search with rank cutoff one, all 68 four-label matroids and all 455
families of three distinct nonempty subsets of four keys, for every
order. It checks 12,552 inputs, including the local span time identity,
recovery of each flat and the last-discount invariant. The checker uses uniform starting weights on permutations, stressing
the probe invariant independently of the price assigned to each path.
It does not test the chain construction or code enumeration.
