# Local costs for the order of difficult labels

[Random search budgets](../prices/SWING_BUDGET.md) let us pay the general
comparison rate only for hidden exceptions. Even a hidden positive
fraction with small local switches suffices for a recursive reduction.

In [the simultaneous switch test](SWING.md) we used a global bound on
how many labels can change at once. We can drop that bound and measure
the cost on a **hidden list in its actual order**. Moreover for the
general conjecture it suffices to handle any known positive fraction
of the labels. Only comparisons are charged.

Fix the matroid and the transcript P, and fix a positive integer k.
Form a hypergraph on all labels, with the switchable (k+1)-sets as
edges. For any U let c(U) count the subsets of U all of whose
(k+1)-subsets are edges. Include the empty set and all subsets of
size ≤ k. This is a purely structural calculation.

Let L be an ordered list of distinct labels. Recursively bisect it into
halves differing in length by at most one, putting the shorter one
first. Each nonsingleton node has a label set U. Define the cost

    W(L) = Σ over nonsingleton nodes U of ceil(log₂ c(U)).

Use zero for lists of size at most one. A set with many switchable
subsets may have low cost because the same ambiguity does not persist
when we restrict to smaller consecutive parts of the list.

## One common menu

Call a label hard if at most k further true comparisons cannot
determine its membership. Every subsequence L of the actual sorted
hard labels has a prefix code of length at most n + W(L), using just
the public matroid and transcript at the decoder.

Send the support of L by a mask. At a node U the first half is a
prefix of the hard list restricted to U. Enumerate all possible such
prefixes over orders keeping U hard. Every shattered set of this family
has every (k+1)-subset switchable, by the [extremal witness lemma](SWING.md#prefix-shattering-forces-a-simultaneous-switch).
The family has at most c(U) members. Indeed **any** set family has no
more members than shattered sets. Split on one coordinate and erase
it. Sets shattered by the union remain shattered, and those shattered
by the intersection can additionally include the coordinate. Induct,
using the sum of the union and intersection sizes.

Send the half's index in the family. The decoder now knows both child
supports. Message boundaries and termination follow from the support
sizes. Thus one menu of at most 2^((1+C)n) lists covers *every* hidden
hard subsequence with W ≤ Cn simultaneously. No designated support
or knowledge of the actual hard labels is needed to construct it.

For example, a sufficient condition on this particular bisection is
that every node U of size t has largest hypergraph clique of size at
most A t^α for constants A and α < 1. At such a node the cost is
O_A(t^α log₂(t+1)). Summing on dyadic size bands gives O_{A,α}(|L|).
This uses clique sizes of the (k+1)-uniform hypergraph. An upper bound
on the size of a switchable set by itself need not bound those cliques
when that upper bound exceeds k.

## Partial predictions

Suppose we can designate a subset V using P. For analysis let e be the
fewest omissions from the actual hard labels of V needed to obtain an
ordered subsequence L with W(L) ≤ Cn. For every fixed η > 0, we can
report membership bits **on V** with expected error count at most

    e + 3ηn

in expected O_{k,C,η}(n log₂(2+m/n)) further comparisons, where m is
the number of comparisons in P before closure.

* [Path halving](PATH_HALVING.md) gives guesses with at most ηn
  mistakes outside the hard labels by its nonblank guarantee (adjust
  the tolerance there by a constant if needed).
* [Hidden chain recovery](HIDDEN_CHAIN.md) on the common menu gives
  a certified sorted chain missing at most ηn members of L in
  expectation. Fix one qualifying L before the coins are tossed.
* [Chain probes](../entropy/CHAIN_SANDWICH.md) with b ≥ 3/η settle every member
  of that chain except at most ηn named labels. Use the settled bits
  wherever possible and the first guesses everywhere else.

The last step is important for a partial result. We never force guesses
outside V, which could have arbitrarily many errors. If the hidden L
itself is large, steps two and three alone certify at least |L|−2ηn
members in expectation even if V was never designated.

## Sufficient condition for linear comparisons

On **every minor** of current size n, prepare in expected O(n)
comparisons a transcript and a designated V with E|V| ≥ δn for some
fixed δ > 0. Suppose E e ≤ δn/1000, with fixed k,C. Then exact matroid
optimisation takes expected linear comparisons on every order. In
particular, it suffices to have bounded simultaneous switches on any
designated linear fraction of labels, measured in the full instance.

Indeed take η = δ/3000. The predictions on V have at most δn/500
expected mistakes. Choose the more frequent predicted bit, reversing
and dualising when it is zero. Among the predicted winners in this
orientation retain a maximal independent set I. If the total mistakes
are z, the correct guesses are independent, so

    |I| − 95 |I outside the optimum| ≥ |V|/2 − 96z.

This has expectation at least 0.3δn. Apply the [noisy partial reduction](../certificates/NOISY.md#accumulating-guesses)
with the option of either orientation. All expectations are conditional
on the fixed input to the current call. No fresh comparison algorithm
for an arbitrary minor of the *prepared transcript* is assumed.
We do not have the required preparation in general.

## Separation from a uniform bound even on a fraction

Take m chains of m labels each with no comparisons between chains and
a uniform matroid of rank floor(m²/2). The actual order concatenates
the chains in an arbitrary permutation. For fixed k and large m all
labels are hard. With at most k extra comparisons, the chain containing
the target lies in an undirected component of at most k+1 chains, so
we may place this whole component first or last and switch the bit.
The internal order can be kept as in the true input.

Every (k+1)-set on distinct chains is switchable. Its earliest context
and the block occupy at most (k+1)m positions, and its latest context
contains at least m²−(k+1)m labels. In fact every subset of density δ
contains a switchable set of order m by taking one member from each
of up to floor(m/3) chains. Thus no positive fraction works with the
bounded-switch condition. But each contiguous interval of t labels
meets at most 2+t/m ≤ 2+√t chains. A clique of more than k labels
must use distinct chains, so the local bill on the entire hard list
is linear. The uniform instance has a direct selection algorithm.
This example separates preparation criteria.

These are written deductions from the switch lemma and earlier
algorithms. The coding and partial prediction arguments are not
formalised in Lean.

## Exact local bound for one-comparison certificates

For k = 1 there is an **exact** algorithm for a single transcript P.
No sparsity or minor hypothesis is needed. Write H for the list of
one-comparison-hard labels in their true order and h for its length.
For any subsequence L of H put e = h − |L|. The expected additional
comparison count on this particular input is

    O(n + min over L of [ W(L) + e log₂(1+h) ]).

In particular W(H) = O(n) suffices. The concatenated chains above
therefore admit exact linear comparisons by this route. The algorithm
does not need W(H), the minimising subsequence, or an error budget.

First use [the single-comparison filter](REDIRECT.md) to learn the
support of H and every membership outside it, for expected O(n)
comparisons. For each possible order on this support keeping its
members hard relative to the **initial** P, assign the following
code. Choose a cheapest L, breaking ties publicly. Encode L as above.
Insert each missing label in public label order by sending its slot
in the growing list using ceil(log₂(1+h)) bits. The support already
determines which labels are missing once L is decoded. Thus this is
a prefix code, and its length on the true H is at most

    n + W(L) + e ceil(log₂(1+h))

for the best choice with the rounded coefficient. The only information
used to build the codebook is P, the matroid and the known support.

For clarity, here is how to sort from such a code using comparisons.
Assign each order mass two to the negative of its code length. Total
mass is at most one. Insert labels in public order. At each step
condition the masses on all previous insertions, and form the resulting
distribution on slots. There is an ordered binary search tree reaching
a slot of positive probability p in at most ceil(log₂(1/p)) + 1 tests.
Indeed lay out consecutive half-open intervals of the given probabilities
in slot order. In each interval choose the dyadic cell containing its
midpoint at the stated depth. The cell fits since its length is at most
half the interval length. The trie of these disjoint cells, suppressing
unary nodes, branches only at cuts between slots. Each cut requires
one comparison to a previously inserted label. Impossible slots can
be ignored. Conditional probabilities multiply to the normalised mass
of the actual order, so all depths sum to at most its code length
plus 2h. Finally fix the known membership bits and scan H.

The same proof can use the number of actual possible first halves at
each node in place of c(U). It also works with any prefix code on
the feasible orders of the known support. The essential extra fact
here is that one-comparison hardness can be identified cheaply.
We lack that step for larger k.
