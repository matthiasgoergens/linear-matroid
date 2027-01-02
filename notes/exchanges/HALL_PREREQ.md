# Independent representatives from public predecessors

[Intersecting losses](HALL_INTERIOR.md) also allows ideals that merely span the candidates, with a hyperplane characterisation.

We can relax the [one-sided matching problem](HALL_DELAY.md) on
the first side as well as the [second side](HALL_SPREAD.md).
This version uses only **public** predecessors. The representatives
are independent in the matroid. For row probes it can cost much less
to skip a label with many predecessors than their number suggests.

Minimise with public order P. The order A extends P and every
A-extension has greedy basis G. A second P-extension p gives H.
For x in H let D(x) contain

* x itself if it belongs to G,
* each t in G preceding x in A, following x in p and capable of
  exchanging with x under P.

Common winners are eligible in both bullets. Let L(x) be the weak
P-downset of D(x).

**Theorem.** Each x in H can be assigned a distinct z in L(x), with
the selected labels forming a basis. Common winners keep themselves.
Otherwise x precedes z in p, z precedes x in A and the two are
incomparable in P. Only the actual members of D(x) are guaranteed
to exchange with x.

Consequently for every Y contained in H,

    |Y| ≤ r(⋃ {L(x) : x in Y}).                                (1)

For a Hall test S in G−H and X the second winners outside the
neighbourhood of S, every D(x) for x in X is contained in G−S.
In particular (1) proves this test whenever the public predecessors
of these local sets together have rank at most |G−S|, counting
the sets themselves. One can test just a subfamily Y when trying
to explain a local shortage. For example, if all the public
predecessors of G−S are spanned by G−S, the desired inequality
follows without a condition on the shape of A.

## Why these particular labels suffice

Write F(x) for the strict p-prefix of x. For **every P-ideal I
containing D(x)**,

    x belongs to cl(F(x) ∪ I).                                (2)

Otherwise start the [reverse scan](HALL_REVERSE.md) over that union.
The common winner case is immediate since then x itself is in I.
Otherwise scan the strict A-predecessors of x in an A-extension
putting x as early as possible. By the end x loses its rank gain
because it loses in that extension. The first trigger t raises
rank even over the enlarged context, hence belongs to G. It was
absent from F(x) and I. The running P-ideal leaves t and x available
and the rank square witnesses a possible exchange. Thus t is in
D(x), a contradiction.

## Constructing one simultaneous assignment

Process H in reverse p order. Retain the chosen labels in K, starting
empty. Each remaining winner x still raises rank over F(x) ∪ K.
Choose a representative raising rank over this same set. Choose x
itself for a common winner and otherwise prefer a member of D(x)
whenever possible. Some member of L(x) always works by (2). If all
were spanned, adding them could not kill x.

For an earlier winner v the context F(v) ∪ K together with v lies in
F(x) ∪ K. The representative raises rank even with v present, hence
adding it preserves the gain of v. This proves the invariant, and
each choice raises rank over K alone. There are r choices.

For a noncommon winner x, the chosen z is weakly below some t in
D(x) in P. Thus z precedes x in A. Its gain puts it after x in p.
The relation x before z in P would imply x before t in P, impossible
for an exchangeable pair. In particular, a strict detour uses the
order pattern

    x before z before t in p,     z before t in P,     t before x in A.

It is used only when every genuine candidate is already spanned by
F(x) ∪ K. The use of the ideal in (2) precedes the construction.
K itself can violate P, as in the earlier reverse scan obstruction.

## Skipping rows at exceptional labels

Use the [directed probes](DIRECTED_PROBES.md) on rows covering all
possible P exchanges except those touching E. Let G now be the true
answer, A its original answer order and p any surviving prediction.
Write u for the true record's unresolved signed forecasts.

Choose **any** P-ideal I containing E ∩ G. The smallest choice is
the weak public downset of the exceptional true winners. Then

    |H−G| ≤ u + r(I) − |I ∩ H ∩ G| + |(H−G) ∩ (E−I)|.         (3)

In particular we may take I to be the public downset of all E if
we want an ideal independent of G. The dual statement reverses the
orders and uses dual rank. The inequality can also be evaluated over
all surviving pairs of records with unlimited structural computation.

**Proof.** Exactly r(I) winners x in H fail to raise rank over
F(x) ∪ I. Indeed scanning p from I gives r−r(I) gains, all of them
original winners. The failures include all common winners in I.
Set aside also the extra winners in E outside I.

For every remaining extra winner still live, run the scan from (2).
The trigger t is a true winner outside I and hence outside E. So
the edge tx has a covering row and its extreme forecast is unresolved
since t precedes x in A and follows x in p.

Use one common A-extension to order the strict ancestors in all
scans, restricting it to the relevant downset each time. A signed
row hosted at x identifies x. For a row hosted at t, two different
columns would be comparable in P, say x before x'. The context just
before t in the scan for x' contains the corresponding context for x
and x itself. Indeed both F and the scanned ancestor prefixes are
nested. The first exchange square now makes t spanned at its second
use, impossible. The two host roles use opposite signs. Thus at most
u columns remain. This proves (3) without multiplying u by any
predecessor count.

### A numerical separation on simple graphs

Start with a clique on m ≥ 3 vertices. Connect a fresh vertex by
edges w and v to two different clique vertices. Add m further vertices,
each joined to those same two clique vertices. Put the clique edges
first in fixed order, then w and v in either order, then all the
remaining edges in fixed order. Skip E = {w}. Only w versus v
is unresolved. Take w first in truth and v first in the prediction.

The [upward count](HALL_SPREAD.md) includes m predicted winners
after w. Its dual includes all the rejected clique edges before w.
For (3) take the clique edges and w. Their rank is m, and m−1
common winners lie there. No additional term is needed. This gives
the exact error of one. The example separates the numerical bounds
only. One direct comparison would settle this instance.

## Scope

[HallPrereq.lean](../../LinearMatroid/HallPrereq.lean) proves (2),
constructs the reverse run with the rank, preference and position
conditions, and proves the rank count for any ideal covering the
indicated candidate sets. The conversion of the run to basis language,
Hall application, row probes and example are written arguments.
The rank excess in (3) can still be large. The general one-sided
matching and linear comparison questions remain open.
