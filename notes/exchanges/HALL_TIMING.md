# Three nonpartners and two maximal winners

[The protected insertion](HALL_TWO.md) removes the maximality assumption and gives one-sided matching through rank four.

Use the [adjacent swap notation](HALL_SWITCH.md). The public order
is P, the first answer G has order A, and the other order p gives H.
Fix a test S ⊆ G−H, let T = G−S and let X consist of the winners in H
that are not partners of S. We seek |X| ≤ |T|.

**Theorem.** This inequality holds if T consists of two maximal
elements of A restricted to G. The elements below them can form
arbitrarily large incomparable families, including an induced 2+2.

This is a statement about a single Hall test. A three-column set
with just two *possible drops* in a larger T need not satisfy the
hypothesis.

## Two rules for a nonpartner

For x in X and an A-ideal I let Fₓ(I) be the gain of x over I
together with the strict p-prefix of x. Along any A-extension it
drops once, at a winner of G. Different columns have distinct drops.
A drop at y in S strictly preceding x in A is impossible. The dot
would show a possible exchange and put x before y in p.

We will also use a version without the full p-prefix. Write Pₓ
for the strict public predecessors of x. Over Pₓ plus a growing
A-ideal of strict ancestors of x, an insertion that kills x must
be a G winner by diminishing returns. If that winner is in S and
later than x in p, the insertion gives a forbidden partner. Therefore
when scanning such an ideal **include its elements earlier in p from
the beginning**. These elements together with Pₓ form a P-ideal.
The remaining S insertions cannot kill x. The same reasoning works
with any larger initial P-ideal leaving x available.

## The forced pattern

Suppose there are three distinct columns in X. Write T = {t,u},
I and L for their strict A-predecessor sets respectively, and
K = I ∪ L. Neither t nor u is in K. For a column consider the
members of T weakly preceding it in A. The set is nonempty, since
taking the column as early as possible has to give a drop by then,
and no strict S ancestor can be responsible.

A column with only t must drop at t when we start with I,t.
Indeed we can continue by completing its remaining ancestors and
then the column, with no other possible drop. This includes the
case that the column is t. Thus at most one column has only t,
and similarly for u.

A column with both has no drop anywhere in K, and must drop by
K+t+u. If two had both, the third would have a single predecessor
type or all three would need just two positions. In the former
case start with the single type's predecessors and its winner,
then finish K and take the other winner. Both double types would
need that same last position. Consequently the three types are

    a has only t,     b has only u,     c has both.

When we start I,t and then finish K and take u, column a drops
at t and c at u. Reversing the roles shows that c stays live on
K+t and K+u and dies on K+t+u. Also a and b have already died on
K. For example in the order L,u then the rest of K then t, the
two positions u,t are taken by b,c. Column a must die by the end
of this prefix since it already dies on I+t.

## Timing in p

Look at the two orders starting K,t,u and K,u,t. The second of
the two winners takes c in each. The first takes the same column
w in both, since the set of dots in the two positions is determined
by the common starting and ending ideals. Then

    p(c) < p(w) < min(p(a),p(b)).

Indeed the dot assigned to t can only move earlier in p as the
ideal before t grows. It is the first p insertion that kills t
over that ideal. At I, K and K+u the assignments are a,w,c.
They are distinct by the live and dead bits on K and K+t.
The argument for u is identical. Thus even before the rank
contradiction there must be a fourth intervening column.

## Where maximality enters

For x among a,b,c let Dₓ be its strict A-ancestors with t,u and
all their successors removed. This is an A-ideal and includes
every strict G ancestor except t,u by maximality. Put

    Rₓ = Pₓ ∪ {i in Dₓ earlier than x in p}.

The set Rₓ is a P-ideal contained in the strict p-prefix of x.
All of Dₓ is spanned by S, since an A-ideal is spanned by the G
winners it contains.

We claim that **Rₐ, Rᵦ, R꜀ are all spanned by S**. For a, it
remains live over Rₐ ∪ Dₐ by the second rule. Every strict public
predecessor lies in the span of Dₐ+t, as does a itself, by taking
a as early as possible in A (if a=t the latter is immediate).
If any public predecessor lay outside the span of Dₐ, it would
recover t over Dₐ and kill a. This proves the claim for a, and
similarly for b. It also shows a recovers t over Dₐ, and b
recovers u over Dᵦ.

For c, D꜀ contains K by maximality and incomparability. Column c
is live over D꜀+t and D꜀+u even with its full p-prefix. Indeed,
extend K+t to D꜀+t. Any drop along the way would be at a strict
S ancestor, and similarly starting with K+u. All public predecessors
of c and c itself lie in the span of D꜀+t+u. A public predecessor
outside the span of D꜀ would recover one winner given the other
over D꜀, killing c in one of these two tests. This proves the
claim. It also proves c has both t and u in its fundamental
support in G, since D꜀ is spanned by its own G winners.

## The contradiction

Interchange names so a comes before b in p. Let

    J = Rₐ ∪ Rᵦ ∪ R꜀ ∪ {a}.

Every member is earlier than b by the timing inequality. The
P-ideal J+b leaves c available. Indeed c cannot precede a or b
in A since both winners precede c. Also J is spanned by S+t,
so c raises rank over J because its support contains u. Adding
b cannot kill c since b wins in p even after J+c.

Now scan K over J+b. It suffices to recover t and u, since c
is spanned by R꜀+K+t+u. To justify this last assertion, over
R꜀+K+t+u scan the remaining strict A-ancestors of c. They end
up spanning c, but no insertion can kill it. Every remaining
G ancestor is in S and already included if earlier in p.
Here and below, when an ancestor outside Dₓ is earlier in p
and is not a G winner, it cannot be the trigger anyway.

Likewise a is spanned by Rₐ+I+t, by scanning the remaining
ancestors of a (immediate if a=t). It is live over Rₐ+I since
I ⊆ Dₐ. Hence a recovers t over Rₐ+I. Similarly b recovers u
over Rᵦ+L. This proves the required spanning after scanning K.

But every winner in K is a strict S ancestor of c, and every
element of K earlier than c in p is already in R꜀. The first
insertion killing c gives a possible exchange, forced by A and
reversed by p. This contradicts c in X.

## Scope

[HallTiming.lean](../../LinearMatroid/HallTiming.lean) checks the
rank and order argument for the intervening column (`bridge`)
given the drop pattern, and the final contradiction (`eliminate`)
given the live and spanning conditions. The classification and
the derivation of these conditions from maximality are written
arguments. The unrestricted Hall question remains open.
