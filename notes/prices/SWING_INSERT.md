# Insert only when the two tests fail

[Random search budgets](SWING_BUDGET.md) let us pay the general
comparison rate only for hidden exceptions. Even a hidden positive
fraction with small local switches suffices for a recursive reduction.

**Theorem.** Fix any matroid, any strict comparison transcript P and
any input extending it. Let s be the largest [simultaneous switch](../lower-bounds/SWING.md)
in P, rounded up to at least one. With H(s) = 1 + log* s and
L(s) = ceil(H(s) log₂²(2H(s))), we can find the exact minimum basis in

    O(n L(s)) expected additional comparisons.

In particular **one transcript with bounded switches suffices for
exact linear comparisons**. Its height, width and number of comparisons
are unrestricted. We need no switch guarantee on subsequent minors.
The algorithm is Las Vegas. As usual ties have public tie breaks and
structural work, even exhaustive enumeration, is free.

The first half alone gives O(n log(2+s)), with a simple algorithm
that uses neither prediction nor recursive repair. It also gives an
input-sensitive linear criterion below. The second half uses a short
random prefix of that very algorithm to exploit [expiry](EXPIRY.md).

## Two tests against a sorted list

Freeze the original problem throughout. For each set T and x in T
record all valid rules of the following two forms, over all extensions
of P. These are computable without further weight comparisons.

* If x comes first in T it wins a place in the global basis.
* If x comes last in T it loses.

Impossible premises are allowed. If T has no rule, T is switchable.
Indeed a comparable pair makes one premise impossible. For an antichain
let A be the union of its strict predecessors and C the exterior minus
its strict successors. If T is dependent over A, some x is spanned by
A and the other members, giving a last rule. If C fails to span T,
some x is outside its closure, giving a first rule. Otherwise inserting
T just after A or just after C in the same exterior extension switches
every member. Thus in **any** set V at most s labels have no rule
naming them on any subset of V. Take those labels themselves as T.

Process a uniformly random permutation of any working subset U of m
labels. Start with an empty sorted list S. On arrival of x use all
rules naming x inside S plus x. Singleton rules settle x immediately.
For first rules take the **latest** of the minima of T minus x.
For last rules take the **earliest** of the maxima. Ignore absent
thresholds. Test x against these at most two anchors.

If any rule succeeds, record the global decision and leave S unchanged.
Otherwise insert x in order, never removing it. Success is monotone as
anchors are added. At the end, for U the whole ground set, contract
certified winners, delete certified losers and run greedy in S order.
This works because the true optimum satisfies every decision.

## Why the searches are cheap

In a set V containing x define d(V,x) to be the shortest contiguous
block in the true order on V containing a rule naming x, including its
whole premise. Default to |V|. At an insertion V = S plus x. A failed
rule inside such a block puts its threshold within d positions of x.
Taking the tightest threshold on that side can only bring it closer.
Search exponentially from both failed thresholds and both ends in
parallel, then bisect the first successful range. This costs O(1+log d)
comparisons including when there is no rule.

Fix V of size j. Partition it in true order into consecutive blocks
of t labels, clipping the last. At most s labels per block have d > t.
Put g = floor(log₄ d). For i ≥ 1 take t = 4ⁱ − 1. For t ≥ j the
tail is empty, otherwise

    #{x : g ≥ i} ≤ s ceil(j/t) ≤ 4sj / 4ⁱ.
    Σₓ 2^g ≤ j + Σ_{i≥1} 2ⁱ #{x : g ≥ i} ≤ 5sj.

Here is the selection bias issue. The retained list need not have
arrived in uniform random order conditional on its final membership.
Instead, fix **any** mask R ⊆ U in advance. Restrict the permutation
to R and score every arrival there by g on its inclusive prefix, even
if the algorithm would have settled it. Write G_R for the sum. Read
backwards, deleting a uniform label from the current set. The previous
display bounds the conditional mean multiplier by 5s. Induction gives

    E 2^G_R ≤ (5s)^|R|.
    E 2^G_actual ≤ Σ_R E 2^G_R ≤ (10s)^m.

The actual score is exactly the score of one such mask since retained
labels never leave. Jensen gives E G_actual ≤ m log₂(10s). This proves
the first bound. It works equally on the first T arrivals conditional
on their unordered set.

### A local alternative to a bound on s

For each dyadic t ≤ m partition U in its **actual** order into t-blocks
as above. Suppose the sum of maximum switch sizes inside the blocks
(tested in the original problem, allowing zero) is at most A m/t^δ,
with A ≥ 1 and δ > 0. No partition need be known. Even for an arbitrary
subset V, d(V,x) > t implies x has no rule inside the intersection of
V with its block. Thus the same tail count A m/t^δ holds on V.
Summing over dyadic scales gives Σₓ d(V,x)^(δ/2) ≤ Cδ A m, by a
geometric series. In the backwards argument for a mask of size r
the product of mean bounds is at most

    (Cδ A m)^r / r! ≤ (Cδ A)^m exp(m)

for Cδ ≥ 1. Summing over masks again bounds the expected sum of log d
by Oδ(m log(2A)). Thus fixed A,δ give linear comparisons even if the
global switch size grows. The algorithm needs neither parameter.

### Charge only for labels actually inserted

There is a stronger version. Fix δ > 0 for the analysis. For each
nonempty mask R define A_R as the least A ≥ 1 satisfying the preceding
condition on **R in its own true order**, with r = |R| replacing m.
Allow any value at least one for the empty mask. With S the random
final set of anchors, the same insertion algorithm costs

    Oδ(m + E[|S| log₂ A_S])

expected comparisons. In particular the local condition need hold
only on possible final anchor sets. There is no need to guess which
labels are settled by the tests.

Indeed write F_R for the sum of log₂ d on the restricted permutation
of R, always inserting. For each fixed R the calculation above gives

    E 2^((δ/2) F_R − r log₂ A_R) ≤ (e Cδ)^r.

The normaliser depends on R and the fixed input, never on the arrival
order. Sum over masks and apply Jensen to the exponent for the actual
mask. This proves the claim. For example, O(m/log(2+m)) retained
anchors suffice regardless of switch sizes, even just in expectation.
More generally one can minimise the bound on each mask over a split
into ordinary labels and exceptions. For q exceptions, multiply by
at most m^(δq/2) for their insertions. At ordinary insertions measure
d in the full retained prefix. Inside a true t-block of the ordinary
labels a witness may now span exceptions. To avoid this issue use
blocks of the **whole mask**, counting switches only among ordinary
members. Then at every backwards step the ordinary tail bound holds
unchanged. The mean multiplier, assigning one to exceptions, is at
most Cδ A r/j at remaining size j. Consequently the bound above
allows replacing |S| log₂ A_S by the least

    |S| log₂ A + (δ/2) q log₂ max(1,|S|)

over these splits. Choose the split separately for each fixed mask
before summing. This exemption is an analysis device, with no change
to the algorithm.

## Stop the insertion process early

Now h = ceil(log₂(2+s)), T = ceil(m/h) for nonempty U. Stop after J
arrivals where J is independent uniform on 0 through T−1. The prefix
costs O(m) in expectation (Th ≤ 2m when h ≤ m, otherwise J = 0).
Test every remaining label against S as above, recording all successes.
Call the failures live. Give each anchor its known slot on S, numbering
slots by the number of anchors at or before the label.

For each live x test whether its slot is within b = 4^(32h) of either
failed threshold's index or either end slot. Each range takes at most
two comparisons. Keep one successful interval as a public bracket.
Otherwise call x far. The large constants just simplify the estimates.

**Few far labels.** Imagine continuing the pilot through T arrivals.
A far next label would be inserted with d > b, hence score at least
32h. The expected number of such steps is at most T/8 since
log₂(10s) ≤ 4h. At each prefix the next label is uniform among the
unprocessed labels. Averaging over J therefore bounds the expected
number of far labels by m/8.

**Few labels in crowded gaps.** In the same imagined run, let z count
the live unprocessed labels in a single true gap of S. Take B = 16h.
The potential

    Σ_gaps max(0,z−B)

starts at most m and never increases. A successful test changes no live
gap. An insertion splits a gap, and some other live labels may cease
to be live. In a gap with z ≥ 4B at least half the labels have at least
B others on each side. Inserting one of these decreases the potential
by at least B, even before extra labels cease to be live. Thus the
expected number of arrivals live in such gaps is at most 2m/B.
Averaging as before gives at most 2m²/(BT) ≤ m/8 expected live labels
in crowded gaps at the stop.

**Public choice.** Among bracketed live labels take a largest subset
such that, including all anchors, at most

    D = 1 + 4B(4b+1)

brackets cover any slot. Structural search suffices. All bracketed
labels in uncrowded gaps would fit, since a bracket covering a slot
comes from a true gap within 2b of it. The algorithm never needs to
identify the crowded gaps. This leaves at most m/4 labels in expectation
outside the decisions and the bracket group. If absolutely no progress
was made, take one label as a group on a one-label chain instead.

## Putting groups together

Repeat on omissions with fresh randomness and the same frozen rules.
Let mⱼ be the input size of round j starting at zero, zero after
termination. Then E mⱼ ≤ n/4ʲ. Contract and delete all global decisions.
Merge the groups' anchor chains from last to first, at expected cost
O(Σⱼ (j+1) E mⱼ) = O(n). Each group bracket lifts to the interval of
merged slots projecting into it by counting just that group's anchors.
Each merged slot therefore sees at most D brackets per group.

Use the [carry argument](CHAIN_TIERS.md#charging-only-for-lists-that-survive).
At stage j solve the remaining labels through group j twice, with later
groups deleted and contracted respectively. Contract winners of the
contraction solve and delete losers of the deletion solve. Greedy
monotonicity justifies both. The difference in ranks is at most the
number of later labels, bounding the carry to the next stage. Hence at
most 2mⱼ labels enter either solve. All original anchors remain usable
for comparisons. The [exact overlap bound](EXPIRY.md#exact-consequences-and-limits)
charges O(L((j+1)D)) per label conditionally on the preparation.
Since D is polynomial in 2+s and L((j+1)D) ≤ O((j+1)³ L(s)), the
geometric sum proves the theorem.

This leaves the general preparation problem open. For example, without
comparisons the balanced uniform matroid already has s = n/2.
The extra cost of producing P must be counted in any application.

## Formal scope

[SwingInsert.lean](../../LinearMatroid/SwingInsert.lean) checks the uncovered
set implication, sum and moment bounds for abstract backwards weights,
the mask sum, geometric series, central split and omission arithmetic.
[SwingSample.lean](../../LinearMatroid/SwingSample.lean) supplies the rule
lemma and extremal tests. The connection to the random algorithm,
local criterion, bracket construction and overall theorem above are
mathematical proofs, not an end-to-end Lean verification.

[Small exhaustive checks](../../scripts/check_swing_insert.py) derive rules by
enumerating compatible orders, then try all arrival permutations on
twelve binary instances of sizes four through seven. They check
decisions, finger distances, score moments, gap potential and the
final basis of the insertion algorithm. They do not simulate expiry.
