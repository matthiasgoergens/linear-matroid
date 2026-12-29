# Discovering a large deletion by learning its generators

[Screening projected ranks](../projections/RELEASE_SCREEN.md) chooses among many reference bases and hidden row sets before solving one release.

In the [five-base game](../prediction/WIDE_CAP.md), a useful plan can
require a linear number of deletions. Previously the [menu selector](PAID_MENU.md)
could guess these deletions from a public list and tolerate another
O(n/log n) unknown keys. Now one can choose **any flat of rank
O(n/log n) in a second public matroid** as the paid deletion. Its
size can be linear. No list of its elements or its generators need
be supplied. The matroid testing winners and the matroid describing
deletions may be completely different.

For example take a list of reference bases. At each, form its
bipartite graph of improving exchanges. Write R for rows (basis
members), U for columns, and N(S) for the actual cheaper columns
adjacent to S. If a near-minimum cover has a column side that is a
low-rank flat of the public auxiliary matroid on U, we can recover
a cover of comparable size at a selected basis. The row side can
be arbitrary. This works even if the residual edges are isolated
pairs with no [matching spread](FLOW_SCREEN.md). The relevant
hindsight score is

    max over bases and eligible H of
        |{x in R : N({x}) ⊆ H}| − |H|.

The guarantee allows an extra O(n/log n) hidden columns for free in
the benchmark. We pay for every deletion in the output. Every row
with no remaining cheaper neighbour wins after deleting those
columns, by its fundamental cocircuit. Thus a linear positive score
on every five-base instance would suffice for the general conjecture.
This condition on the input plans is open.

## Selection theorem

Set ℓ = ceil(log₂(2n)). Use at most exp(Bn/ℓ) plans, as in the
[rank extension](RANK_PILOT.md). Plan i has a fixed initial deletion
A, at most a options per target outside A, and a public closure
operator cl on the remaining keys. These data are fixed before
the fresh coins. The local tests are fixed independently of the
further deletion. Each accepts a hereditary family of cheaper key
sets and has a public safe set rule with at most d successful
appends as in the [slot test](RANK_PILOT.md#what-can-a-slot-accept).
In particular a failing option has a forbidden witness of at most
d+1 surviving cheap keys. Parameters B,C,a,d and ε > 0 are fixed,
with a positive integer and d a nonnegative integer.

Choose a closed set H of **height** at most m = floor(Cn/ℓ), meaning
that every sequence in H in which each key escapes the closure of
its predecessors has length at most m. For matroid closure this is
rank. The closure is extensive, monotone and idempotent. We may
also choose Y of at most m additional keys. They may overlap H.
For comparison on small inputs cap |Y| also at εn/10.

With hindsight maximise the number of targets outside A ∪ H ∪ Y
with a passing option after those deletions, minus |A|+|H|.
Call the maximum OPT, including abstention at zero.

**Theorem.** In expected O(n) comparisons on each order, return
a plan with actual deletion W and certified passing targets outside
W, with expected count minus |W| at least OPT − εn. Abstention is
allowed. All certificates hold on every completion. The paid part
H still has height at most m. We allow O(n/ℓ) additional keys in
the output, with a different constant. Structural work can be
exponential.

For the local rank application choose each contraction flat in
M ∖ A once. When it meets H ∪ Y, still contract the entire original
flat in the test and ignore the deleted keys outside it. This only
strengthens the winning condition. We do not recompute an arbitrary
new set of tests as a function of H.

## How many patterns can a sample see?

Count a target in the **analysis** when it lies outside A ∪ H and
passes after removing A ∪ H ∪ Y. We count even a target in Y.
Removing such targets at output costs at most |Y| in addition to
the deletion fee. This convention handles repeated draws.

Fix the true order, a plan, and any list of l test positions,
possibly with repeats. For all H of height ≤ m and |Y| ≤ u, the
number of binary strings of counted positions is at most

    Σ_{j=0}^{m+u} binom(l+j−1,j) [1+2a(d+1)]^j.                (1)

Here l ≥ 1. A decoder knows the order for this counting argument
alone. Start with H₀ = cl(∅), Y₀ empty and keep both sets inside
their respective hidden sets. Process positions in order.

* If the target belongs to H but is not in H₀, send one letter
  adding that target to H₀ and closing. Ignore non-targets.
* Outside H, a true failure stays a failure for all subsets of
  the hidden deletions. A true success may fail for our current
  smaller sets. Choose an option passing in truth. While it fails,
  take a deterministic forbidden witness for it at the current
  sets. Some member must be in H or Y by heredity. Send the option
  index, the index within the witness and which set to grow. Add
  the member there, closing H₀ after every addition to it.
  Stop as soon as the position passes.

All updates are strict. At most m additions go to H₀ and u to Y₀.
Each settled answer stays correct on the way to the hidden sets.
The letters and their weakly increasing positions thus reproduce
the entire pattern. This proves (1). A generic list of j generator
identities could instead cost j log₂ n bits.

Draw k = ceil(Qn/ℓ) uniform labels independently with replacement,
and sort them. Fix rational 0 < η < min(ε/10,1/10). Pick a small
constant 0 < γ ≤ η, then Q large. With probability at least 0.99
all counted fractions on the sample differ from their population
fractions by at most η, simultaneously over the plans, H and
|Y| ≤ u = m + floor(γk).

Here are details. Use a second independent sample of k. For k
large, conditional on an offending first sample, its first offending
function has probability at least half of an error ≤ η/2 on the
second sample, by Hoeffding. Thus it suffices to bound twice the
chance of a difference above η/2 between the samples for any
function. Randomly swap each corresponding pair independently.
For a fixed trace on 2k positions, the difference is a sum of k
independent signed terms of magnitude at most 1/k. Its tail is
at most 2 exp(−η²k/8). Multiply by the number of plans and (1)
at l = 2k. Writing z = (m+u)/k, the log of (1) divided by k is
at most

    log(m+u+1)/k + z log(e(2+z)(1+2a(d+1))/z)

with zero for the last term at z = 0. Since z ≤ 2C/Q + γ, this
and B/Q can together be made below η²/16. Bounded smaller n can
be solved by sorting and paying the capped additional fee.

## How to find the generators without knowing the order

Use the [paid menu search](PAID_MENU.md#finding-such-a-state),
with these changes. A state names a plan and one option at each
selected draw, starts H₀ at cl(∅) and Y₀ empty, and keeps local
records and safe sets. At grid level λ require throughout

    selected/k − (|A|+|H₀|)/n ≥ λ.

Reject states exceeding height m, using more than m extra keys,
or selecting a target in A ∪ H₀. A key is requested at a selected
position if it is in that option's support, outside its current
safe set and outside H₀ ∪ Y₀. Membership in a safe set continues
to be valid even when some recorded keys are later deleted. We
only need an acceptable superset of the surviving cheap keys.

For each fresh uniform key, order the states by the dearest
requesting target, using the sorted sample. Probe prefixes of
normalised mass at least τ as in the paid menu search. For a
marked state with positive key y make up to three children.

1. Add y to H₀ and close.
2. Add y to Y₀.
3. Append y at the dearest requesting position, if acceptable.

Give each legal child one sixth of the old weight. On the good
path prioritise the first action for keys in the hidden H and
the second for remaining keys in the hidden Y. Otherwise the
third is legal by heredity. Start this path with every counted
draw and one true option per draw, including at targets in Y.
Selecting them is allowed and their tests use the same deleted
key set. Choose the grid level by rounding down from OPT/n − η
on the good sample. If OPT ≤ 2ηn abstention
already suffices.

There are at most 2m+dk updates on this path. Total surviving
weight starting from one is at least exp(−P) with

    P = Bn/ℓ + k ln(a+1) + (2m+dk) ln 6.

As before the sum of marked masses is at most 2P. Take
τ = γk/(200n), T = ceil(400Pn/(γk)), and cap probes at
ceil(T+2P/τ) per grid level. Work at sufficiently large n so
k ≤ n. For a state drawn from a uniformly chosen pre-round
distribution on the good level, the expected number v of distinct
outstanding positive keys is at most n(2P/T+τ) ≤ γk/100.
All these estimates are conditional on the fixed good sample.

**Read out v directly.** For each key compare against the dearest
requesting sampled target of that state if present. This costs
at most n comparisons. Discard the trial if v > γk. Otherwise
append all these keys to Y₀. Every selected position now passes
by the safe set rule. There is no sample loss when a newly removed
key is itself a selected target. The uniform estimate applies to
the enlarged Y₀, so population count less the paid fee is at
least OPT − 3ηn on a successful trial. Inspect the whole plan
in d+1 batches of [set minima](../batches/SPARSE_MAXIMA.md) and
deduct at most 2u for extra deletions and lost targets. For
sufficiently large n this is at most ηn.

Markov and the sample bound give success probability at least
0.98. Repeat independently a constant number of times to bring
failure below η, keeping the best verified score, including zero.
The total expected cost is linear since k log n and T+2P/τ are
linear and all other parameters are fixed. This proof bypasses
the sequential deletion pass of the rank extension.

## What this forces on a hard prior

Consider the [negative sequence](PAID_MENU.md#a-test-with-a-hard-stop)
if it exists. After any expected linear comparison preparation,
give each of exp(O(n/ℓ)) proposed bases B its own public closure
on the outsiders. For every fixed C the following maximum has
expectation o(n), allowing the sets to depend on the true order.

    max ( |S| − |H| )
    over B, S ⊆ B, closed H of height ≤ Cn/ℓ,
    with |N(S) ∖ H| ≤ Cn/ℓ.

Include zero as an option. Indeed take Y = N(S) ∖ H and use the
selector with arbitrarily small fixed error. A linear expectation
on a subsequence would yield a linear expected certified gain.
Truncation at a sufficiently large fixed multiple of n loses at
most h times the timeout probability, contradicting the game bound.

For a more concrete test choose a public seed P and take the
auxiliary matroid to be the restriction of M/P to outsiders
disjoint from P (take P ⊆ B). A profitable row set cannot have
its improving neighbours concentrated on a flat over P of small
additional rank and fewer outsiders than rows by a linear margin.
The size charge counts all outsiders in the flat, including any
already in the closure of P. The seed itself is never deleted.

## Size of the family

For an example take m blocks with b parallel classes of b labels
each, and make the auxiliary matroid the direct sum of rank-two
truncations of these partition matroids. Choosing one class in
each block gives b^m different rank-m flats. With b² of order
log n and m of order n/log n, this exceeds exp(O(n/log n)).
One can add a linear common set of loops to make each flat linear
in size. This counts distinct exact choices. It gives no lower
bound against approximating them with other plans.

[Lean](../../LinearMatroid/FlatMenu.lean) checks the abstract
variable-length trace decoder, local update logic, witness escape
and weight shrink arithmetic. The counting, probability bounds,
learner and matroid application are written arguments.
