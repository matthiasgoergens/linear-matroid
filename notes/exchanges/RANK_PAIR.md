# Choosing both endpoints by rank alone

[Rank-only sparse search](RANK_SPARSE.md) now extends this to any fixed number of endpoints.

The [field algorithm](PAIR_ROUTE.md) searches for two vectors whose
linear combination agrees longest with a target. We can drop the
representation. The main hurdle is that fixing a different endpoint
for every query changes the matroid in which we search for its mate.
One comparison structure can serve all these contractions.

## Result

Let A and O be bases of rank r in a matroid. They may overlap. The
elements of A are dates in a hidden strict order. At cut j retain the
first j dates and **contract all later dates**. Write M_j for this
contraction. Suppose the nonloop parallel classes of O in every M_j
are independent after taking one representative per class. Include
a dummy loop called the root among the allowed endpoints.

Given q targets x, for each choose two endpoints whose span contains
x in M_j for the largest possible j. Repetitions are allowed. This
takes expected O(r+q) date comparisons on any fixed order. Rank
queries and all work independent of the date order are free.

**Consequently one simultaneous round of [deadline probes](DEADLINE_PROBE.md)
with unrestricted endpoint choice costs expected O(n) comparisons
on every matroid.** Work in the dual. Use the preceding solution as
A, original coordinates as O, and dates in reverse of the strict
dual scan. A greedy prefix spans precisely its selected basis prefix.
Contracting it leaves independent parallel classes on O, since each
rank increase grounds one class or merges two by the two-endpoint
explanations. To see this, use the class representatives as basis.
Contracting a label with two essential coordinates makes them
parallel and leaves all other representatives independent together
with either one. A singleton simply becomes a loop.

Keeping dates strictly below a price threshold is therefore exactly
the probe condition at that price. Optimising the number of retained
dates also works at price ties. Feed the chosen pairs to the previous
three batches to recover numerical deadlines and the actual spanning
explanations. Later deadlines preserve old reports.

## Setup and two primitives

The stored vertices are O and the root. Every date splits one prefix
class in two as j increases. In fact reversing a one-element
contraction can split several parallel classes in general, but here
the class count grows by exactly one by the rank assumption.
Classes only refine. Include loops as the root class throughout.

Use the [parallel table](../projections/PARALLEL_TREE.md#the-tree-of-dates)
to encode these classes by symbols. For each nonroot vertex b find
the earliest date in its fundamental support on A by shared minima.
This is its birth, when it first becomes a nonloop. Use zero symbols
off its support. At other dates include its birth in its symbol.
For vertices of common birth w, use the same symbol at w. At any
other date i, use their parallel classes after contracting
A−{w,i}. These symbols agree exactly through the prefixes for which
the vertices are still parallel or loops. This follows by exchanging
w for one vertex and reading the other's fundamental support in
the new basis. The root has only zero symbols. The
[table tree](../projections/TABLE_ROUTE.md) identifies the splitting
dates and a witnessing pair of vertices at each split.

For each of any batch of proposed endpoint sets of size at most two
find the first date where it fails to span its target. Use the
[forced basis calculation](DEADLINE_PROBE.md#three-batches-of-minima)
on A, treating later dates as higher priority. Ignore the root and
duplicates. Force the endpoints, then take the earliest nonforced
date in the target's new support. An empty set means no failure.
This costs a constant number of shared extrema batches on A.
The calculation works on the restriction to the basis and the
endpoints, reading the target's support without making it a competitor.

## A sample keeps only its own split dates

Keep the root and a uniform half (rounded down) of the other
vertices. For this sample S let R be the dates that split S, found
by its own table tree. Recurse with dates R, contracting A−R.
The induced prefix classes on S are unchanged at corresponding cuts.

Here are details of why compression works. At a date a outside R,
the rank of S does not change when a is contracted after the later
dates. Hence a is independent over S together with all later dates.
At any cut, omitted dates among those retained are jointly independent
over S and the contracted suffix. Add them from latest to earliest.
Each sees a subset of the set over which it was independent.
Consequently contracting them preserves ranks on S. This argument
includes the full cut, where S without the root is still a basis.

The same contraction preserves **all strict preferences among
candidate pairs at any cut where some sampled pair works**. If x is
spanned by S at that cut, adding x does not change this independence
argument. Ranks on S plus x are preserved too. Equivalently, a date
outside the span of S cannot make a previously losing pair span x
when x already lies in the span of S. Thus every maximiser returned
by the compressed recursion is a true sample maximiser. If the
whole sample fails at a cut it does not matter what compression
says there.

## Extending a sample answer

The root-only instance is immediate. Otherwise get the best sample
pair a,b recursively and find its first failure date j in the current
instance. If there is none, keep it. Suppose u,v witness the split
at j. Test all pairs from the root, a,b,u,v for success through j.
These are a constant number of proposed-pair tests per target.

Why is this enough? At cut j−1 the target has a unique minimal
support among the independent nonroot classes. It uses only the
classes of a,b. When passing to cut j its support can use only
those old classes and the children of the split. Indeed contracting
the date j back either kills one representative or identifies two,
and taking the old representatives together with that date spans
all their lifts. More explicitly, in M_j the date j lies in the
span of the two splitting representatives (one may be the root),
by exchange. Thus x is spanned by a,b,u,v. Its minimal support
must be a subset of their classes. If any pair works, some tested
pair works.

If improvement is impossible, keep the old answer. Otherwise
**every improving pair has an endpoint in a child missing from S**.
Only the splitting class can acquire an unrepresented class among
the possible support just identified. If both children were present,
the sample could already improve.

As in [pair search](PAIR_ROUTE.md#one-sample-layer), find the
maximal sample-free prefix classes using closest sample rows and
their first differences. If exactly one child is missing, take that
block. It is the block with departure j. If both are missing, take
the block containing u, which contains the entire parent.
For each endpoint z in this block, find its best mate by the next
procedure. Compare the resulting pairs by batched failure dates
and maxima, preferring infinite scores. There is a full optimum
among them. The fixed-optimum argument in the field proof bounds
the expected number of trials by O(q). The feasibility check can also be omitted by charging
unsuccessful trials to the [fixed failure witnesses](SPARSE_ROUTE.md#why-even-unsuccessful-trials-are-cheap).
The prototype uses this shortcut. Skip splits with both children
represented, and **include the incumbent** in the final maximum
because every trial may be strictly worse.

## Searching for a mate after forcing z

Here z is a nonroot endpoint. The root is always sampled. In the
matroid contracted by z, the problem is to find a vertex b that
keeps x in the span of b for as long as possible. For each trial
we will compute, using **two batches of minima** and unweighted
work, a set of bad dates for every b. Say b passes a cut if no bad
date for b occurs through that cut. We need two properties.

1. At each cut the passing vertices are either empty or one whole
   prefix class in the **original** table.
2. A longest passing vertex is a best mate in the contraction.

The masks can differ for every trial. No new date order is learned.

### Removing the date at which z becomes nonzero

Let e be the birth of z. In M/z use the basis A−e. At each cut,
contracting its remaining suffix has the same effect as contracting
the original suffix and z. Before e this follows since e is spanned
by z and the dates later than e. From e onwards the suffix is
unchanged. Compute e for every z by shared minima.

If x is a loop in M/z, every mate works and we return the root.
Otherwise let w be its birth on A−e, again by shared minima.
Before w the actual mate condition is vacuous. From w onwards
we need b parallel to the nonloop x in the contraction.

### Masks on the dates other than e

Let T be the support of b on A−e in M/z.

* If w is missing from T, mark T together with w bad.
* Otherwise mark i different from e,w bad exactly when x,b are
  independent after contracting z and A−{e,w,i}.

Before w, a vertex passes these tests exactly while it is a loop
in the contraction. For the second case, retaining just w and an
earlier i makes x parallel to w. Independence then means i occurs
in T. At and after w the tests say that b was born at w and is
still parallel to x. This is the same support test as in the
parallel table. A vertex born earlier cannot become parallel to
x after w, since contracting back to the earlier cut would make x
a loop while leaving b a nonloop. A later birth cannot work either.

### Restoring a single class before w

Forcing z merges the root class and the class of z. Before w these
two original classes can both pass. If e < w, take an endpoint u
of the tree edge witnessing the original split at w. Mark e bad
for b exactly if its **original table symbol** there differs from
u's. If e > w, never mark e. These decisions use a batch of
comparisons of e with w.

Before e the merged class was one original class anyway. Between
e and w, the two possible classes were separated at e. Their
symbols there distinguish them, so at most one whole class passes.
At and after w, the nonloop class parallel to x in the contraction,
if present, is one original class. It cannot be either of the two
merged classes. No valid mate there is excluded by the marker.
Indeed a vertex born at w after forcing z must leave the merged
class at that very split. It therefore agrees with u before w,
including e when e < w. If no vertex can match at w, all mates
already tie in actual score. This proves both properties.

## Routing masks without comparing dates separately for each trial

Reuse the original tree and the sampling search of
[table routing](../projections/TABLE_ROUTE.md#searching-with-only-the-departure-labels).
Here are the changes for a query with vertex-dependent masks.

Recursively find the longest passing sample anchor a. Keep the
original masks throughout this search, even for dates no longer
in the recursive sample. Test a's earliest bad date among the
current maximal sample-free blocks' departure dates. If it is j,
look up that block. Check that a agrees with its representative
before j by a first-difference minimum including j. Also check
that j is not bad for the representative. Only if both checks
pass, replace a by a tournament winner from that block.

If some y beats a, its first split from a is exactly a's first
bad date. Until then y passes and a belongs to the same class.
At the split y still passes and a cannot. No sample vertex can
agree with y through that date, by optimality of a. Thus y's
departure is exactly that date and the lookup succeeds. Every
strict improvement is in the block. If a lookup skips an earlier
bad date, the entire block agrees with a through the earlier
failure and cannot do worse. When a itself has no bad date there
is no lookup.

Inside a block learn all pairwise first differences in one batch.
For a contest between c,d at their first difference i, prefer d if
i is not bad for d, otherwise c. If either is strictly better the
loser first fails at i and the better one passes there. This proves
the tournament rule even if both candidates failed earlier.
The sample recursion terminates at one vertex.

## Comparison bill

At a pair-search layer with l nonroot vertices all comparison keys
are its l dates. Building the table trees and grouping the missing
vertices costs expected O(l). There are O(q) proposed pairs plus
O(q) expected trials. A batch of Q extrema costs expected
O(l log₂(2+Q/l)), hence O(l+√(lQ)).

The inner mask search on Q queries has the same bound. At an inner
layer of size h, the departure labels and the tree path labels
come from h split dates. Use the restricted table to compute
first differences between stored vertices. For mask lookups,
intersect each mask just with the current departures as above.
The expected sum of squared block sizes is O(h) by the nested-class
tail bound in [table routing](../projections/TABLE_ROUTE.md#paying-for-the-sample).
This pays for learning all within-block comparisons of vertices.
Thus the inner layers cost O(h+√(hQ)) each in expectation and
sum geometrically. Use fresh samples inside the mask search.

Applying concavity to the trial count gives O(l+√(lq)) per outer
layer, also summable geometrically. This proves the theorem. Many
ranks can be queried and large tables materialised. The result
is strictly about weight comparisons.

## Checks and boundary

[Lean](../../LinearMatroid/RankPair.lean) proves preservation under
one unused date and the divergence, departure, safety and tournament
lemmas for coherent masks. The proof that the masks are coherent,
the recursive assembly and expectation bounds above are written
proofs.

The [rank prototype](../../scripts/rank_pair.py) has access only to
a rank function and batched comparison oracles. The
[checker](../../scripts/check_rank_pair.py) compares it with all
pairs on 300 instances over three finite fields and 100 extensions
of the Vámos matroid. For the latter it also checks the mask class
property and every fixed mate query. The oracles scan their sets.

Even perfect endpoint choice can stall. In the uniform matroid
of rank r ≥ 4 on two disjoint bases, put all columns before all
rows in primal order. All direct deadlines are the third column's
price. At any higher threshold the only available labels are at
most r−3 columns. Two more columns cannot span a row. The same
holds in reverse. Uniform selection is easy by other means. The
example rules out relying on repeated deadline updates alone.
