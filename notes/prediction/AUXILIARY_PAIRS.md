# How much can auxiliary problems cancel?

[Count repair](../repair/COUNT_REPAIR.md) charges for changes in the total
number of wins of each key. We can deliberately add optimisation
problems on the same keys, recover all answers and throw away the
extra ones. When can this hide large changes in the original basis?

Fix two possible increasing weight orders P,Q, with minimum bases
G,H of the same matroid. Write A = G ∖ H, B = H ∖ G and m = |A|.
Order the keys by

    i ≺ j  iff  i is earlier in P and later in Q.

Join b in B to a in A when b ≺ a. This is the **opposite** direction
to the guaranteed [inversion matching](../exchanges/INVERSION_MATCH.md).
Let ν be the maximum matching size in this new graph.

**Theorem.** Add any fixed collection of auxiliary minimum-basis
problems, even with repeated keys. Let X(P), X(Q) be the aggregate
win counts, including the original problem. The best possible value is

    min ½ ‖X(P) − X(Q)‖₁
      = m − ν
      = max over downsets D of (|G ∩ D| − |H ∩ D|).

A downset contains every predecessor of every member. Disjoint
two-key minimum queries attain the optimum. The lower bound holds
even for auxiliary greedy increments of real submodular functions.

## Proof

Transform Q into P by moving each next desired key i leftwards
into place. It passes only keys j with i ≺ j. With S the prefix
just before such an adjacent swap, the change in greedy increments
of a submodular function f is a transfer from j to i of

    f(S+i) + f(S+j) − f(S) − f(S+i+j) ≥ 0.

All other increments stay fixed. Every auxiliary task therefore
adds nonnegative total difference on every downset. As the full
difference sums to zero, its positive part has mass half its
one-norm and dominates every downset sum. This proves the lower
bound. Repeated keys are covered by grouping their occurrences
before applying the swap argument.

For any U contained in A, its downward closure contains exactly
N(U) elements of B by transitivity. Its surplus is at least
|U| − |N(U)|. Conversely take U = D ∩ A for any downset D.
Then N(U) is contained in D ∩ B. Hence the maximum surplus is the
maximum matching deficiency m − ν. To see this directly, at most
m − ν members of any U are unmatched and all matched members have
distinct neighbours. For equality start at all unmatched A vertices
and follow alternating paths, going to B along unmatched edges
and returning along matched edges. Every reached B is matched
(otherwise augment), and the reached A vertices have precisely
the reached B vertices as neighbours. Their size difference is
the number of starting vertices.

Finally add a rank-one problem on each matched pair {b,a}. It picks
b under P and a under Q, cancelling both discrepancies exactly.
The remaining 2(m − ν) nonzero entries have magnitude one. ∎

## What this says about one predictor

For just these two possibilities, the minimum worst-case L1 error
of a common integer prediction is m − ν. The triangle inequality
gives the lower bound. On the unmatched coordinates use the smaller
of the two counts, and elsewhere their common value. The predictor
need not have the correct total rank.

More generally, couple two draws P,Q from the same distribution
in *any* way. For every fixed augmentation and predictor,

    E k ≥ E [m − ν].

This also works conditionally at a node of a comparison tree, after
choosing the tasks and predictor from the history. A large value
rules out a small prediction error there. It gives no comparison
lower bound for other strategies. Pairwise optimal augmentations
can depend on the pair, so a small value alone gives no common
construction for a whole distribution.

For example take disjoint pairs (1,2), (3,4), …, (2m−1,2m),
each with quota one. Let P be increasing. If Q reverses the
entire list, the bridge queries (2,3), (4,5), … cancel everything
except the two ends, giving deficiency one for m positive.
If Q reverses only within each pair, the two bases are exactly
the same as in the first experiment, but now ν = 0. Thus even
the entire pair of answers misses the relevant distinction.

For the uniform matroid every a in A precedes every b in B in P,
so ν = 0 for every pair of orders. This is a limitation of
cancellation despite linear selection being available.
