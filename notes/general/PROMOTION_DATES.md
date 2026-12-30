# The dates of membership changes can carry a full log-star logarithm

[Scanning the difference](CHANGE_SCAN.md) recovers all membership changes without either basis, paying only for swaps that fail to cancel.

[Changing the packet basis](PACKET_DATES.md) can encode Ω(n log₂ H) bits in the splits alone on simple graphs. A joint code pays only for the mask changes beyond linear cost.

Can the [future tree](FUTURE_TREES.md) decoder just remember **which**
labels ever flip? Even with a fixed traversal and no uncertainty at
either end, the dates can carry Θ(n log₂ H) bits for H = 1 + log* n.
This is a separate cost from [naming the tree](TERMINAL_DATES.md).

**Theorem.** Fix any ε > 0. There are arbitrarily large connected
simple binary matroids with a single public legal tree of depth
h = Θ(H) and a family of strict orders as follows.

* The initial optimum, final lifted leaf basis, all labels that
  ever change and their directions are public. No label flips twice.
* At every split supply the reference lifted from the leaves, a
  cover of all crossing exchanges at that reference and even **all
  their comparison outcomes**. These are identical on every input.
  Total cover size plus trigger count is at most εn.
* Recovering the true local optimum masks throughout this particular
  tree requires Ω(n log₂ H) bits of advice plus comparisons, even
  with O(n) wrong label visits in total. This holds on average for
  uniform independent choices below, including randomised recovery
  with O(n) expected errors.

The upper bound follows just by naming each label's flip time.
The lower bound concerns arbitrary legal traversals. We do not force
the optimiser to choose this traversal. Returning the root answer
on this promise costs zero. In particular this is no lower bound
on [signed probing](../prices/SIGNED_MEDIAN.md), which may learn
the extra bits from comparisons or bypass these masks altogether.

## A binary group with many promotion orders

For any h choose an h by h binary matrix A admitting at least
h! / 2^h good column permutations. A permutation is good if for
every t the first t columns in that order restricted to the first
t rows are independent. Indeed for a uniform random matrix and a
fixed permutation, expose each successive leading square, exposing
its new diagonal bit last. Conditional on earlier success its
determinant has coefficient one there. The chance of all successes
is 2^(−h). Average over the matrix. In particular A is invertible.

Use a group with h main coordinates and p = Kh additional coordinates
for a fixed positive integer K, to be chosen large. Include

* the p additional unit vectors, called pads, with first pad f,
* h cheap vectors uᵢ = f + eᵢ, with eᵢ the main unit vectors,
* the h columns of A on the main coordinates, called the reservoir.

Put pads first, then cheap vectors, then reservoir in any good
order. After deleting u₁ through uₜ, greedy takes all pads, all
remaining cheap vectors and the first t reservoir columns.
Indeed quotienting by the first two sets leaves exactly the first
t main coordinates. Thus the identity of the new winner on each
deletion can encode almost a whole permutation. The pad f keeps
the representation simple even if A contains a unit column.

## One tree, independent choices at every bottom group

Start with one group consisting just of its pads and reservoir,
a free basis. This is height zero. Build a node of height j from
q = 2^s disjoint copies of height j−1 on independent coordinates,
where s is the number of labels of a copy. Add u_{h−j+1} in
**each** bottom group of the node. Add one more vector z, the sum
of all pad and reservoir basis vectors of this node. Call it the
trigger. Stop at height h. Take h sufficiently large for the fixed
cutoff in the legal tree definition.

All triggers come last in the input. Distinct triggers have distinct
nonzero sets of supporting groups since the tree branches. Every
other vector lives in one group. Hence the matroid is simple.
Each internal node is connected even after omitting the newly added
cheap vectors. At the basis of pads and reservoir, z touches every
basis member and every other nonbasis vector has nonempty support.
All triggers lose under greedy because the earlier vectors span.

At each internal node take **one** closed block consisting of
everything except the newly added cheap vectors. Mark z as trigger.
The block has full rank even without z, so all remaining cheap
vectors in the final slice are loops (here and below this slice
contains only the newly added ones). Deleting z from the block
leaves exactly the disjoint copies, split into singleton components
when j = 1. Thus this is a legal recursion. For node size m we have

    qs ≤ m ≤ 2qs+1,    s ≤ ceil(log₂ m),    qs > ceil(log₂ m)³.

The added cheap vectors number at most qs. These inequalities give
both cap tests, and each increase in height raises log* size by at
least one and at most two. The starting size is (K+1)h, so h = Θ(H).

Let g count bottom groups and N = gh count reservoir labels. Then

    n = (K+2)N + number of triggers,    number of triggers ≤ g−1.

Use the pad and reservoir basis as reference at every internal
node. Only the new cheap vectors receive crossing edges. Cover by
these labels, paying N altogether. All cross comparisons are fixed
since pads precede cheap vectors and reservoir follows them.
The reference also gives a minimum cover of the improving crossings
in the sense that each new cheap vector has a reservoir neighbour,
in a separate group, giving a matching of the same size. Taking K
large gives the promised ε. The root wins pads and cheap vectors,
the leaves win pads and reservoir. Each step sends one cheap vector
per group to a losing singleton and promotes one reservoir member.
Any interleaving of the groups within each category preserving local
orders works. Use a fixed order of groups to define the input law.

## How much information is missing?

Write the history of a reservoir label as its h bits at the internal
nodes on its path. If promoted on transition i, numbered 1 through h,
its history has i zeros then h−i ones. Even promotion at the final
transition is detectable. The vector of win counts determines every
chosen permutation. Thus its entropy is at least

    g log₂(h! / 2^h) ≥ N log₂ h − O(N).

Suppose a decoder has a transcript and predicted histories, possibly
nonmonotone. The absolute difference of predicted and actual win
counts for each label is bounded by its number of wrong visits.
Transmit the correction as one sign bit and the magnitude in unary
with terminator. This uses at most 2N + D bits for D wrong visits.
The augmented transcript identifies the input. Hence even on
average advice length plus comparisons plus D must be at least
N log₂ h − O(N) for prefix-free advice. Condition on public random
coins for the same result. With a bounded advice field, simply pad
it. For arbitrary variable-length advice doubling its length plus
one makes it self-delimiting.

More generally for expected distortion d, use magnitude quotient
and remainder modulo b = max(1,ceil(d/N)), sending the quotient
in unary and the remainder in ceil(log₂ b) bits. The price lower
bound becomes

    N log₂(h / (1+d/N)) − O(N).

Rounding each promotion date down to a multiple of 1+floor(d/N)
matches this to additive O(N) bits for 0 ≤ d ≤ Nh. Thus linear
advice alone can tolerate a constant fraction of the **visits**
as errors here, but cannot make the fraction tend to zero.

## What to exploit next

The obstruction disappears if we spend O(N log h) comparisons
sorting the public reservoirs. These sets are visible from
the public representation. Even without coordinates, group the
retiring cheap vectors by their common pad neighbour in the lifted
basis and pool their reservoir neighbours. Invertibility ensures
every reservoir member occurs. This costs o(nH), although writing
all exact histories takes superlinear bits. A useful replacement
for a uniform linear advice bound would allow comparisons in
publicly identifiable small groups, then charge only **residual**
uncertainty to the [signed search](../prices/SIGNED_MEDIAN.md).
The groups in this example are available in advance. General
public splits are chosen online.

[Lean](../../LinearMatroid/PromotionDates.lean) checks the win-count
distortion, date identity, correction code and finite transcript
bound. The binary construction, tree and expected-length statements
are written proofs. The [small audit](../../scripts/check_promotion_dates.py)
enumerates all matrices and permutations through h = 4 and tests
actual greedy masks and trigger exchanges on reduced binary-branching
trees. It does not simulate the asymptotic cap sizes.

## A causal replacement for the date fields

Here is a sufficient condition applicable to **any** public traversal,
including one chosen adaptively. At a visit v let Gᵥ be the actual
local optimal basis and use the comparison transcript just **before**
the decoder must produce that mask. Use any set D of labels containing
all labels whose local membership ever varies on their path. Taking
all labels is allowed. In the fundamental graph at Gᵥ keep only edges

* with **both** endpoints in D, and
* whose true inequality is still unproved at this deadline.

Let k be the sum of the matching numbers in these graphs, V the
number of label visits and n the number of labels. The whole
sequence of true masks has a causal description of length

    2n + O(log₂(V+2) + k log₂(2+V/k)) bits,

with zero product term at k = 0. In particular V = O(nH) and
k = O(n/log₂(2H)) suffice for linear cost. We can alternatively use
the sum of **public upper bounds** on these matching numbers if
estimating them is easier. No decoding of the future tree is needed.

Send membership in D and the initial bits. At each node take a
smallest vertex cover of the retained graph. Send its positions
in the visit stream together with local membership bits. By
bipartite matching duality this costs k positions and k bits.
Send V and k self-delimited, then the subset index in the V
positions and the k bits. The positions are ordinal numbers in
the public stream. This header can be read before the identities
of future nodes are known. The usual binomial bound gives the cost.

To decode, force the local bits outside D and on the named cover,
contracting winners and deleting losers. They agree with Gᵥ. Every
exchange at its residual basis is an original exchange at Gᵥ with
both endpoints surviving, hence its correct direction is proved.
Greedy on any extension of the public comparisons therefore gives
exactly the residual basis, by local optimality. Lift the forced
winners. This proves the claim even if an element changes many
times. A tape inconsistent with a public history can abstain.
In the signed argument one can use a complete tape as a record,
with the true tape chosen in hindsight. This trick charges the
mask cost only, leaving the separate issue of hidden split prices.

In the example D includes the retiring cheap vectors and reservoir
members. One can pre-sort each group of 2h such labels without
knowing their promotion order. Once the permanently losing triggers
and permanently winning pads are forced, the residuals are direct
sums on the groups, so k = 0. In general the algorithm must buy
the comparisons **without knowing D**. The criterion singles out
a smaller target than covering all residual exchanges on all visits.
