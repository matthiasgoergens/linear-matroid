# Read one small interval, then climb back up

[Exact feedback](FEEDBACK.md) allows a whole sibling answer before forecasting the next block, even after unsuccessful guesses.

The [shared checks](SHARED_CHECKS.md) algorithm pays a double logarithm
of the number of proposed masks. Here is a case where that factor
disappears, even for exponentially many proposals and **a linear
number of wrong bits**. The useful property is how much seeing half
an interval tells us about its other half.

Let G be the minimum basis in a strict order on n labels. Masks need
not be feasible. Write d_I for fractional Hamming distance on I.
Partition the *unknown price order* recursively at its median into
halves of sizes differing by at most one. Stop at sizes at most 2b,
where 1 ≤ b ≤ n. We never construct this whole tree.

## A prediction theorem

Give a nonempty list A of masks. For a child J of I with I at depth i,
consider the local list

    A(J) = {Z in A : d_J(Z,G) ≤ 5/16}.

Suppose on every edge this list has size at most

    B_i = 2^(2^(c(i+1)))

for some fixed positive integer c. Only the actual order and actual
answer matter. There is no restriction on the original list size.

If some Z* has d_E(Z*,G) ≤ 1/10, we return a listed mask of error
fraction at most 13/80 with probability at least 1/2. If distinct
listed masks have distance at least 2/5 on E, we return Z* itself
with at least that probability. On **every** input, promises or not,
the expected number of comparisons is

    O_c(n + b R(min(n,2b))),                                  (1)

where R(t) is the worst optimal expected comparison rate through
size t. Structural work, including searching the list, is free.

Take H = 1+log* n, F = ceil(H log₂(2H)) and b = ceil(n/F).
The [general solver](../general/FUTURE_TREES.md) makes (1) linear.
Alternatively use b = ceil(n/log₂(2n)) and sort at the bottom.
For separated lists, if Z* has at most O(n/P) wrong bits where
P = F ceil(log₂(2F)), [repair](../repair/ROOT_REPAIR.md) gives
**exact expected linear comparisons** under the promise. Allow a
sufficiently large constant times n comparisons for repair. Repeat
independently on timeout. Each trial succeeds with constant probability
by Markov conditional on finding Z*, and every completion is exact.
One can interleave the general solver to ensure termination even
without the promise.

## The algorithm

Pick a uniformly random label and descend only through its intervals.
Linear median selection exposes the two halves at each visited node.
For an interval I the relevant matroid contracts all cheaper labels
outside I and restricts to I. Its greedy mask is exactly G on I,
because the predecessor rank increment is unchanged.

Solve the bottom interval exactly. Keep every proposal with error
fraction at most 1/4 there. Ascend one edge at a time.

* If the list is empty or exceeds B_i on returning to parent I at
  depth i, abort with an arbitrary original mask.
* Run shared checks **only inside I** on the current list, with fresh
  random labels. Estimate every error fraction to within 1/32 with
  failure probability at most 2^(−i−5). Keep the masks whose observed
  error is at most 9/32. At the root return a minimiser of the observed
  error before filtering. If the root was solved directly, use its
  exact scores.

At depth i the number of random probes is O(ln(2B_i) + i + 1).
The binary searches cost O_c((i+1)|I|) comparisons, including sorting
the distinct probes. Since child size is at most 2|I|/3, these costs
sum to O_c(n). The caps ensure this even on bad inputs. The median
work is also linear.

Fix the input and one Z*. The first nodes on each path with error
fraction above 1/4 are disjoint. Together they contain at most four
times the total number of errors of Z*. Thus the chance the selected
path ever goes bad is at most 2/5. This uses a uniform *label*, so
rounding the halves is harmless. A union bound conditional on the
path and earlier replies loses at most another 1/16 for sampling.

On the remaining event Z* survives every filter, and every survivor
has true error at most 5/16 on the interval just tested. Thus the
cap never aborts. The root minimiser has true error at most
1/10 + 2/32 = 13/80. Its distance from Z* is at most 21/80, so
separation implies equality. The prediction errors do not accumulate
over the ascent because we always score the **original** proposals.

## A weaker, local covering condition

In place of cardinality, it suffices that A(J) have a cover by B_i
balls of radius 1/64 in **parent** distance d_I. Centres may be
arbitrary masks. On ascent search for such a cover of the actual
survivors, aborting only if none exists or the list is empty. Assign
each survivor to a covering centre. Estimate centre errors to 1/64
and use those estimates for every assigned mask. The triangle
inequality gives the same 1/32 guarantee at constant extra cost.
Keep the whole filtered list, even if many masks share a centre.
The cover is recomputed on each edge. In particular copies with
arbitrary disagreements outside I have no cost at this step.

The proof needs the covering condition only on the selected path
when Z* survives. A probability ρ of encountering a bad edge on
that path subtracts at most ρ from the success guarantee.

## How large can such lists be?

For sufficiently large n and log₂ n ≪ b ≤ n, there exist lists of
floor(2^(b/100)) masks separated by at least 2/5 such that for **every**
subset J of size m ≥ b and every string on J, fewer than

    t = ceil(64 log₂(2n/m))

masks lie within fractional distance 5/16 on J. This is uniform over
every input order, even one chosen after seeing the list. Every
nonroot node has size at least b. At child depth i+1 its size is
at least n/3^(i+1), so t = O(i+1) and an absolute c suffices.

Draw the masks independently and uniformly. For a fixed subset and
string, Hoeffding bounds the single-mask probability by
exp(−2(3/16)²m) ≤ 2^(−m/10). Union bounding over t choices of
indices, subsets and strings gives at most

    (en/m)^m 2^m 2^(−9mt/100)

at each m. The sum tends to zero. The probability of any close pair
is at most 2^(2b/100) exp(−n/50), also vanishing. Random masks here
demonstrate the size of the permitted lists. They give no reason to
expect coverage of the true optimum of an arbitrary instance.

## Consequence for the general question

On the [local record prior](LOCAL_RECORD.md), after C expected
comparisons propose any list adaptively. With b = ceil(n/F), the
probability of **both** a 10% hit and the local covering condition
on every edge is O_c(a(1+C/n)), by (1) and the
[rare success test](CLUSTER_TEST.md) at 13/80 < 0.1735. Thus if
linearity fails, even a short description of the alternatives on
each successive doubling of a solved interval is hard to obtain.
Conversely a linear preparation achieving both with constant
probability on every such prior would prove linearity. We do not
know that preparation. The list of all masks gives perfect coverage
but can require exponentially many centres already on the last edge.

[Lean](../../LinearMatroid/WindowList.lean) checks the first crossing
bound, filter, separation and path budget. [Shared checks](../../LinearMatroid/SharedChecks.lean)
checks the slot search after sorting. The construction of the
experiments, probability estimates and reduction are written proofs.
