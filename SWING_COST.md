# Local costs for the order of difficult labels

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
* [Chain probes](CHAIN_SANDWICH.md) with b ≥ 3/η settle every member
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

This has expectation at least 0.3δn. Apply the [noisy partial reduction](NOISY.md#accumulating-guesses)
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
