# One-sided matching through rank four

[Two targets in arbitrary rank](HALL_PAIR.md) combines with this result to cover rank five.

[Many protected insertions](HALL_STAR.md) extends this argument to any number of singleton representatives.

The [two-winner argument](HALL_TIMING.md) can dispense with
maximality. The key is to keep the last column out of the scan.

Take the first basis G, its answer order A extending P, and the
second order p with basis H. For S ⊆ G−H put T = G−S and X = H−N(S)
as in the [swap test](HALL_SWITCH.md). For x in X write

    B(x) = {t in T : t = x or t precedes x in A}.

**Theorem.** Any three distinct columns of X together have at least
three labels in their B sets. In particular |X| ≤ |T| whenever
|T| ≤ 2. The one-sided matching conjecture holds for rank at most four.

Indeed B(x) is always nonempty by taking x as early as possible.
Two columns cannot both have the same singleton B set, since both
would drop at the same label in a first order putting that label as
early as possible. For rank at most four, every Hall test with at
least two targets leaves at most two winners. A singleton test always
has a partner by putting its target last among the labels that can
precede or equal it (the [late dot argument](ANSWER_ROWS.md)).
This proves the rank claim given the three-column theorem.

## Reduction to three types

Suppose the union of three B sets is {t,u}. If t precedes u, start
an A-extension with all strict ancestors of u followed by u.
For a column having u in its B set, all strict ancestors of u other
than t are either outside G or S ancestors of that column and cannot
take its dot. Thus it must drop at t or u, since completing its
ancestors gives no further opportunity. A column having only t
drops at t if we put the strict ancestors of t and then t first.
We can do this within the indicated prefix. Three dots cannot fit.
The reverse comparison is symmetric.

Hence t,u are incomparable. Write I,L for their strict A-predecessor
sets and K = I ∪ L. The [forced pattern and timing](HALL_TIMING.md#the-forced-pattern)
apply unchanged. Only T labels weakly preceding the columns were
used there. Relabel the columns and interchange the two sides so

    B(a) = {t},    B(b) = {u},    B(c) = {t,u},
    p(c) < p(a) < p(b).

In particular a drops at t after I, b at u after L, and c drops at
the second of t,u after K in either order. The first and last of
these facts are about the full strict p-prefix of the column in
question.

## Keep only earlier ancestors

Let Rₓ consist of the strict A-ancestors of x earlier than x in p.
This is a P-ideal containing every public predecessor of x. Write
cl for matroid closure. We shall use

    t ∈ cl(Rₐ + a ∪ I),       c ∈ cl(R꜀ ∪ K + t + u).          (1)

Here + adjoins one element. For the first inclusion, a is live over
Rₐ ∪ I by its dot. It dies on adding t. Indeed if a differs from t,
scan the remaining strict A-ancestors of a after adding t. By the
end a is spanned since it loses in G. None of the remaining labels
can kill it. A trigger would itself win in G by diminishing returns,
so would be an S ancestor after a in p. That would witness a partner
of S, since the running P-ideal leaves both labels available. Exchange
now gives the first inclusion. For a = t it is immediate. The same
scan for c after t,u gives the second inclusion.

## Why the initial union is safe

Set E = Rₐ ∪ R꜀. We need c live over E. It is not enough just to
point to the timing, since Rₐ can contain labels later than c in p.

Let D be the strict A-ancestors of c outside the weak A-upset of u.
Start at K+t and extend to D. Column c stays live even with its full
strict p-prefix, since any new trigger would be an S ancestor of c.
Thus it is live over R꜀ ∪ D.

Let F be the G winners weakly preceding c. The set R꜀ and c lie in
cl(F), since the weak downset of c is an A-ideal. Of the winners
outside the weak upset of u, all those in F are already in D.
All others can be added without affecting this rank gain. Indeed
a subset of G−F is independent even over the whole flat cl(F), so
adding it gives identical increments with and without c. This
proves c stays live after adjoining every winner outside the upset.
Those winners span Rₐ, since u does not weakly precede a. This proves
the claim. As a wins after E+c in p, c stays live over E+a too.

## The protected insertion

The P-ideal E+a leaves c available. In particular c cannot precede
a in A because u precedes c and does not weakly precede a.
Start with E+a and do the following.

1. Scan L in A order. Any insertion killing c gives a partner
   since all G winners in L are S ancestors of c and R꜀ already
   contains the earlier ones.
2. Insert u. It raises rank even over E+a+c together with L.
   Indeed the dot of b at u after L makes u live over L together
   with the full strict p-prefix of b, which contains E+a+c.
   Consequently inserting u preserves the gain of c.
3. Scan I in A order. Again any insertion killing c gives a partner.

All unions are P-ideals and c remains available. But by (1) the
final set spans t and hence c. This contradiction proves the theorem.

The important asymmetry is that we used a as an actual insertion and
b only through its dot. Inserting the public predecessors of b at the
start would require an extra independence argument.

## Scope

[HallTiming.lean](../../LinearMatroid/HallTiming.lean) proves the
timing inequalities and general scan lemma. [HallTwo.lean](../../LinearMatroid/HallTwo.lean)
proves the final contradiction given the initial gain, recovery and
span conditions, the protecting dot and the stated order hypotheses.
The classification, derivation of these hypotheses and rank-four
corollary are written proofs. A general failure now needs at least
two targets, three remaining winners and rank at least five. The
theorem concerns weak ancestors, not the smaller sets of possible
dot positions used in the swap test.
