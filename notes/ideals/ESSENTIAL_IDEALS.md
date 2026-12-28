# Which quota implications can we add for free?

After some comparisons let P be the known precedence order.
An ideal contains the predecessors of each of its labels. These
are exactly the possible cheap prefixes. Write r for matroid rank.

Keep just the quotas |B ∩ A| ≤ r(A) for P-ideals A. By the
[ideal extension lemma](../exchanges/SWAP_COMPONENTS.md) this gives a matroid J
with rank

    j(X) = min over P-ideals A of r(A) + |X − A|.

On ideals j agrees with r. Hence greedy agrees in every compatible
order, since both answers are given by the prefix rank jumps.

Can we impose *more* implications on the sets allowed as quotas?
An implication x ← y requires every retained quota containing y to
contain x. It makes no assertion about the weights. For example
all labels in a uniform matroid may imply one another even before
we know any comparisons.

## A largest answer

Call a P-ideal A essential if for every other P-ideal B,

    r(A) < r(B) + |A − B|.

Form Q* by including x ← y exactly when every essential A containing
y also contains x. This is a preorder extending P.

**Theorem.** For any relation Q containing P, keeping just Q-ideal
quotas preserves every possible greedy answer if and only if Q is
contained in Q*. Thus all individually safe implications can be
added simultaneously. There is no search over families of rules.

Indeed the rank of every P-ideal is determined by the answers,
by counting winners on a completion beginning with that ideal.
If an essential A ceases to be an ideal, every remaining term in
the formula for A is strictly too large. Conversely every P-ideal
A has an essential witness B with r(A) = r(B) + |A − B|. To see
this, replace any inessential set by a different ideal attaining
equality. Rank drops, or rank stays constant and size strictly
increases. Equality composes by the triangle inequality for
|A − B| and the rank bound r(A) ≤ r(B) + |A − B|. Hence the
process terminates at the required witness.

In fact j(X) can be computed using just the essential ideals for
**all** X, by replacing a minimiser by its witness. Equivalently
the essential ideals are the cyclic flats of J. For a cyclic flat
F, omitting a member of F cannot attain equality because deleting
that member preserves rank, and a proper superset raises rank.
So F itself must occur in the minimum. Conversely an essential
ideal must be the unique minimiser even among all sets using j:
any tying set X has an essential witness B, which must be the
original ideal A by composition. Then |A − X| + |X − A| = 0.
Uniqueness rules out an outside label of zero marginal or an
inside coloop.

## Approximation and its limit

For any comparison target N, the largest value of r_N(A) − r(A)
on P-ideals occurs on an essential ideal. Indeed replace A by its
witness B and use r_N(A) ≤ r_N(B) + |A − B|. For a relaxation N
formed by keeping just Q-ideal quotas with Q extending P, this
gives an even stronger statement:

    max over essential A of r_N(A) − r(A)
      = max over all X of r_N(X) − j(X).

Use an essential minimiser for X. Also r_N ≥ j because we only
removed quotas. Thus an error of at most d on the essential tests
costs at most 2d whole summands of *any* direct-sum minor of J,
by [summand stability](SUMMAND_DISTANCE.md).

For example suppose Q is covered by w chains. Then N cannot have
more than w independent parallel pairs as a minor. In a Q-chain,
replacing an earlier independent-set member by a later absent
label preserves independence, since no quota count increases.
This property persists under deletion and contraction by testing
with a fixed basis of the contracted set. In independent parallel
pairs two labels of different pairs cannot have this relation:
take the earlier label and the mate of the later one. So if J
contains t independent parallel pairs as a minor, necessarily

    w + 2d ≥ t.

This rules out a universal bounded-width, bounded-error shortcut
at the empty transcript. It also gives a way to check the scope
of a proposed preparation. With such a Q, the [price algorithm](../prices/PRICE_CHAIN.md)
on J already costs expected O(n log₂(2+w+d)) further comparisons.
The calculation of Q* itself uses no weight comparisons but may
take exponential work. Finding a cheap initial transcript that
helps on general matroids remains open.

[Lean](../../LinearMatroid/EssentialIdeals.lean) proves existence of the
envelope, the essential witness, the largest-relation criterion
for ideal rank equality and the one-sided additive test. The cyclic
flat interpretation and comparison consequences are written proofs.
