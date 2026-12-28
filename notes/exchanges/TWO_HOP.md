# Where new exchanges can appear

[Order windows for crossing dots](DOT_WINDOW.md) bound matching
loss by counting possible departures and arrivals separately in
each column. Two exceptions can create quadratically many new
reversed exchanges while the bound certifies zero crossing dots.

Fix two optimal bases, remove k exceptional labels from the two
exchange graphs, and recompute the second optimum while preserving
the first. A new exchange at the second basis can join formerly
separate components. Where can this happen?

**Both endpoints are within two directed steps of a small set of
labels in the old graphs.** The directions are different on the
two shores. There are at most k starting labels on each shore.
One can choose them by matroid greedy with arbitrary public costs.

For example, suppose each surviving reversed component on the
second side has at most b labels, and the two surviving **full**
fundamental graphs each have maximum degree Δ. Then the loss in
[robust disagreement matching](DOT_CELLS.md) is at most

    k + b(1 + Δ²) k.

The original first-side components can be arbitrarily large. Unlike
[the earlier neighbourhood bound](REFIT.md), this uses only **old**
graphs to bound the damage. No degree constraint is imposed on the
exceptions or on any newly computed basis. The more local estimate
below permits arbitrarily large degrees and components away from the
chosen neighbourhoods.

## The two bases and the two directions

Contract common winners and delete common losers. We now have one
matroid M of rank d with ground partitioned into two bases G and H,
greedy under strict orders P and Q. We can discard exceptions outside
this ground since the graphs here are induced. In the graphs at G
and H direct exchanges from a basis member to an outsider.

Use the [one-sided reduction](REFIT.md). Contract the exceptions in G,
delete the exceptions in H and recompute the Q optimum. Contract the
new common winners and delete the new common losers. This leaves

    G = I ⊔ X,     H = J ⊔ Y,     |I| = |J| = t ≤ k.

Indeed each original H winner outside the exceptions stays a winner
after deletion, and contracting the exceptional G labels loses at
most their number of further H winners. The survivors U = X ⊔ Y
have complementary P and Q bases X,Y in A = M / I ∖ J. In
B = M / J ∖ I the Q basis is Y as well.

The two **old** directed graphs on U have precisely the arcs

    x → y    if X−x+y is a basis of A,
    y → x    if Y−y+x is a basis of B.

Here x ranges over X and y over Y. These graphs are induced from G,H.
Use all their arcs, regardless of the orders. The **new** graph is
at Y in A. Call y → x extra if it is new but absent from the old
graph at Y. We will locate even the extra arcs that do not reverse.

## The localisation theorem

Write W = I ∪ J. Choose any basis of (M / W)|X and let C be the
omitted X labels. Independently take any basis of (M* / W)|Y and let
D be the omitted Y labels, where M* denotes the dual. Then

    |C| = r(W) − t,       |D| = r*(W) − t,
    |C| + |D| = r(W) + r(U) − d = λ(W) ≤ 2t.

Indeed I ∪ X and J ∪ Y span in M and M* respectively. The sum uses
the dual rank formula. The connectivity is that of the entire set W
put aside, which can include additional labels beyond the exceptions.

**For every extra arc y → x simultaneously,**

* x is in C or an old directed path c → v → x exists with c in C.
* y is in D or an old directed path y → u → e exists with e in D.

In particular, every extra arc can be put between two old paths to
make a walk of length at most five from C to D **when traversing the
extra arc backwards**. The old paths use the indicated directions.

### Proof at the X endpoint

Work in M / I, retaining J for now. For x in X let S be its old
fundamental support at Y in B. Then S ∪ J spans x. If the new
support has an extra member y, S cannot span x in M / I, by minimality
and uniqueness of the support within the basis Y.

Let T = X ∖ C. The marginal rank of J over T is the same as over
the empty set. Indeed T is independent both before and after contracting
J, by construction. This equality persists throughout the closure
of T. Adding that closure in place of T cannot change either rank,
and diminishing returns squeezes every subset between the same two
bounds.

Suppose x escapes the claimed neighbourhood. Then x belongs to T.
For every v in S all its X support lies in T, since an omitted c in
that support would give c → v → x. Hence S ∪ {x} lies in the closure
of T. The marginal of J is unchanged from S to S ∪ {x}, meaning
that contracting J cannot change the greedy test at x over S.
But S alone did not span x and S ∪ J does. This contradiction proves
the first assertion.

### Proof at the Y endpoint

Apply the same argument to M* with I,J and X,Y interchanged.
In A* the reference basis is Y and the recomputed basis is X.
In B* the old second basis is X. Complementation reverses each
fundamental arc, and the extra arc becomes x → y. Thus the two
steps from D in the dual are precisely two steps **to D** in the
original graphs.

## The matching bound

Use the old reversed A edges (y before x in Q) for rows and the old
reversed B edges (x before y in P) for columns. Take undirected
components. These parts can only refine the surviving original parts.

For c in X let F(c) be c and all X endpoints of two steps from c.
For e in Y let R(e) be e and all Y starts of two steps to e. Mark
every old column meeting

    ⋃_{c in C} F(c)  ∪  ⋃_{e in D} R(e).

Write V for the union of marked columns. **At least d−t−|V|/2 target
pairs survive.** To see this, take the [canonical dots](DOT_CELLS.md)
of P,Q in A. They match X to Y by inversions inside rows and inside
the new reversed components at Y. Every new reversed edge crossing
old columns is extra, with both endpoints in V. Thus no new reversed
component crosses between V and its complement, and outside V each
stays in one old column. The dots inside V number exactly |V|/2.
Discarding them proves the bound. Old paths witnessing membership
in a column need not coincide with the new paths.

In the bounded case each neighbourhood has size at most 1+Δ².
Thus |V| ≤ b(1+Δ²)λ(W), giving the opening estimate. In general
give each possible root the weight of the union of the old columns
it would mark. Minimise the sum of weights of the omitted labels
by taking maximum-weight bases in the two indicated minors.
This bounds |V| even with intersecting neighbourhoods. It also
suffices to count X labels in the union, omitting the factor 1/2
from the loss formula, since the dots balance V. One can swap the
two original orders to use the cheaper direction.

No extra weight comparisons are required in this proof about two
possible worlds. To use it in [adaptive prediction](../adaptive-tests/ADAPTIVE_BALLS.md),
one still needs a comparison procedure making the paid regions
small for relevant pairs of worlds. Bounds on the degrees of the
**reversed** graphs alone would not bound the two-step paths here.
Thus this does not settle arbitrary matroid optimisation.

## Verification

[Lean](../../LinearMatroid/TwoHop.lean) constructs a single omitted list
with the marginal rank count and proves the simultaneous endpoint
theorem from spanning supports. It works directly with M and prefix
I. Use `neighborhoods` again on the dual for the other direction.
The dual translation, one-sided reduction and counting dots in the
marked union are written arguments. The underlying dot theorem is
[formalised separately](../../LinearMatroid/DotCells.lean).

Run `python3 experiments/two_hop.py`. On 2,500 seeded binary instances
of rank 4–14 it checked 12,502 extra arcs and 1,243 canonical pairs
crossing old columns. Each instance uses three choices of the two
bases defining C,D. The script checks actual endpoint containment,
the connectivity identity and the canonical pairs, independently
of the Lean proof.
