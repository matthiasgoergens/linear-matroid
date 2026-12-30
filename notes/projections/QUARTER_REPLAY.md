# One spare pair or two passes suffice to reach the optimum

In [directed rounding](DIRECTED_ROUNDING.md) a comparison is allowed
only when a little mass could move either way. The cheaper endpoint
then takes as much as possible. At an all-half start the amount is
½ and each label participates just once.

Can this rule even express the greedy optimum? Here are two positive
answers with small modifications. Throughout, M has rank r on 2r
labels and v is the feasible vector of all halves, equivalently the
labels partition into two bases. Prices are strict and we minimise.
Let G be the greedy optimum, identified with its indicator.

* **One extra pair.** Add a publicly cheapest and a publicly dearest
  label by the construction below. There is a schedule of ordinary
  maximal moves reaching the augmented optimum. The two extra labels
  are compared only to each other, last. All original comparisons
  are disjoint pairs.
* **No extra labels.** Compare disjoint pairs, moving ¼ each time.
  Replay the same pairs in the same order, moving another ¼ without
  more comparisons. This can reach G **if and only if** G fills all
  initially tight sets. In particular it works at every strictly
  dense half start. Each replay step is maximal.

In both versions, at each new comparison **any still unpaired label
can be prescribed**. The partner may depend on that choice and on G.
In fact every pair is an exchange at the final optimum. These are
representation theorems. The proof chooses partners using G. It does
not find them from the unweighted matroid alone.

## The common list of pairs

We first construct a virtual path of feasible fractional bases from
v to G. Here only the direction actually taken must be feasible.
At state c all unpaired labels have mass ½ and others agree with G.

Choose any unpaired label. It has a still unpaired partner such that,
writing x for the winner and y for the loser,

    c' = c + (e_x − e_y)/2 is feasible,     G − x + y is a basis.    (1)

In particular x is cheaper. Replace c by c'. Every choice satisfying
(1) preserves the invariant, so we never need to backtrack.

Here is a proof of the symmetric exchange property used in (1).
Suppose x is prescribed. Let A be the smallest c-tight set containing
x, and B the largest G-tight set excluding x. These exist since tight
sets at either point are closed under union and intersection. Then

    c(A−B) ≥ r(A) − r(A ∩ B) ≥ r(A ∪ B) − r(B) ≥ G(A−B).

At x the inequality of coordinates goes the opposite way. Therefore
some y in A−B has c_y > G_y. Every c-tight set containing x contains
y. Every G-tight set containing y contains x. The slacks away from
tightness are at least ½ at c and at least one at G, proving (1).
If y is prescribed interchange c and G in this argument. This proof
also works with any target basis, though only the optimum guarantees
the correct price directions.

## Keep one pair in reserve

Use the [free product](../structure/SHARED_PADDING.md#the-construction)
of a single coloop, M and a single loop, in that order. Write a,b
for the inclusion bits of the two extra labels in a tested set with
original part X. Its new rank is

    min(r+1, |X|+a+b, 1+r_M(X)+b).

The matroid has rank r+1. Greedy takes the cheap extra label, then
runs original greedy, then skips the dear extra label, by evaluating
the prefix ranks. The new uniform half start is strictly dense in
the sense that every nonempty proper subset has positive slack.

Keep mass ½ on each extra label throughout the virtual path.
The new mass c(X)+(a+b)/2 respects all three bounds. In fact it has
at least ½ slack against the third, since c(X) ≤ r_M(X). If X
contains one live endpoint and omits another, it has at least ½
slack against the size and total bounds too. So either direction
is possible, and the box forces the step to be exactly ½. This
holds for **any** sequence of feasible one-way half moves on M.
At the end allocating the whole spare unit to either extra label
is feasible by the formula. Compare them and finish.

For any terminal original basis D, improving exchanges at D plus
the cheap extra label are exactly those at D. The cheap label can
never be profitably removed and the dear one can never profitably
enter. Thus the [integral Hall score](FACE_FLOW.md#a-stronger-weighted-hall-test)
at density ½ increases by exactly ½. The spare pair by itself
cannot supply an asymptotic gain.

## Replay without extra labels

Assume every initially tight set is G-tight. In the virtual path
it stays tight. Indeed if a set is tight at both c and G, (1)
prevents it separating x,y in either direction.

Use the same virtual states c₀=v,…,cᵣ=G twice. The physical states are

    (v+cᵢ)/2    on the first pass,
    (G+cᵢ)/2    on the second pass.

The first pass ends exactly where the second begins. Every step moves
¼. A midpoint is tight precisely on the sets tight at both endpoints.
On the first pass these are exactly the original tight sets. On the
second they are the current virtual tight sets also tight at G.
Neither family separates the chosen pair by (1). Hence either direction
is available, and no existing tight set is broken. In the second
pass x goes from ¾ to one and y from ¼ to zero, so the step is maximal.
Necessity follows because no bidirectional step can break a tight set.
The [monotonicity argument](DIRECTED_ROUNDING.md#why-every-hall-certificate-survives)
therefore applies throughout both passes.

### Why the delay matters

Use K₄ with edges in price order a,b,c,d,e,f and triangles ade, bce,
acf, bdf. The optimum is abc. Starting at halves, choosing b over e
satisfies (1), since ace is a basis. Moving the full half immediately
makes bdf tight at rank two. The target contains only b there.
No subsequent bidirectional moves can reach it. Quarter replay allows
this very first choice. This example rules out arbitrary first choices
satisfying (1) for the unmodified rule. It does not rule out all
maximal schedules on the original strictly dense matroid.

## A comparison problem left by the reduction

On the [strict game](../prediction/STRICT_GAME.md) instances, universal
expected linear comparisons are equivalent to finding a sufficiently
reliable **partial list** of disjoint pairs. More precisely it suffices
to find, at some fixed positive comparison price t on every test prior,
a list of q disjoint pairs with

    E[q − 32e − tC] > 0,

where C includes comparing the pairs and e counts pairs which are
not a winner x and a loser y with G−x+y a basis. We can even require
that moving virtual half units in the observed directions keeps the
successive vectors feasible. Output the cheaper endpoints. Each
wrong answer costs at least one exception, so the strict game applies.
Conversely an exact solver gives all r pairs with zero exceptions by
(1), with any prescribed rule for naming the next live endpoint.
Only this converse uses the prescribed-endpoint freedom. The condition
allows abstention and does not ask to identify the exceptions.

The unmodified maximal-step question on strict half starts and the
linear-comparison construction of good pairs are still open here.

## Verification

[Lean](../../LinearMatroid/QuarterReplay.lean) proves the symmetric
partner lemma from integer submodular caps and set sums, the per-cut
midpoint and spare-pair bounds, and the endpoint arithmetic. The
assembly into schedules, free product and comparison reduction are
written arguments. The [finite check](../../scripts/check_quarter_replay.py)
explores all legal virtual moves for all 3,480 compatible target bases
of the 405 labelled six-element binary half starts. It checks 31,440
states and 50,400 moves, representing 25,920 complete schedules.
