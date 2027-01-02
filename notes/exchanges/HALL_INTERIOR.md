# Intersecting the losses from several public prefixes

[Variation within a row](ROW_VARIATION.md) allows individual starting ideals and exhibits a sharp obstruction to unit charges.

The [predecessor bound](HALL_PREREQ.md) pays rank for a public
ideal containing all candidate partners. We can use any ideal
**spanning** the candidates and intersect the sets of winners lost
under the different contractions. Two such ideals can beat the
best single rank bound by an unbounded factor, even on simple
connected binary matroids.

There is an equivalent hyperplane test. In particular **the one-sided
matching holds whenever each hyperplane is spanned by a public ideal
inside it**. This is a condition on the public order and the matroid,
independent of the weights. Below we also give a prediction criterion
allowing an arbitrary collection of skipped edges.

## Which winners must disappear?

Use the predecessor notation. P is the public order, A the first
answer order with basis G, p a second order with basis H. Let F(x)
be the strict p-prefix of x. For x in H take D(x) to consist of x
itself if common and all t in G that precede x in A, follow x in p
and can exchange with x under P. Define

    loss(I) = {x in H : x is spanned by F(x) ∪ I},
    core(W) = intersection of loss(I) over P-ideals I spanning W.

Scanning p after contracting I drops exactly r(I) winners. This
does not tell us *which* winners drop. Keeping their identities
matters here.

**Lemma.** If D(x) is contained in W, then x belongs to core(W).
In fact it suffices for a particular ideal I that F(x) ∪ I span D(x).

Suppose x remains live over F(x) ∪ I. If it is common it is itself
a live candidate. Otherwise scan the strict A-predecessors of x in
topological order until it dies. The trigger raises rank over the
whole starting set. It is in G since it would win even scanning
just the A-predecessors. It follows x in p and the rank square
over a P-ideal makes it a possible exchange. Thus D(x) has a member
outside the span, a contradiction.

For a [Hall test](HALL_DELAY.md) S in G−H, set T = G−S. Every
nonpartner column has D(x) contained in T, hence

    |S| − |N(S)| ≤ |core(T)| − |T|.                            (1)

The right hand side is nonnegative since loss(T) has size |T|
and is contained in every loss(I) used here. A smaller test for
a subfamily of columns uses the union of just their D sets.

## Hyperplanes and a sufficient condition for matching

For a flat L let int(L) be its largest P-ideal, consisting of the
labels in L whose public predecessors also lie in L. Then

    x is outside core(W)
    iff some hyperplane L avoiding x contains F(x)
        and int(L) spans W.

Indeed a witnessing ideal together with F(x) extends to a maximal
set leaving x live. This is a hyperplane. Conversely int(L) itself
is a witnessing ideal. This gives a transcript-only test when W
and the prediction are public.

If every hyperplane is spanned by its interior, then core(W) equals
loss(W) for every W. Whenever x survives contraction of W, extend
F(x) ∪ W to such a hyperplane. In particular (1) proves all the
Hall inequalities. For a given test we need only one suitable
hyperplane for each x surviving contraction of T. For example,
extend T to a basis by scanning p. For a surviving x take the
closure of this basis minus x. It contains F(x) by the greedy
construction. It suffices that its interior span T.

There is a more local obstruction. If a nonpartner x survives
contraction of T, every hyperplane L containing T and F(x) but
avoiding x admits labels t,z with

* t an actual exchange candidate in D(x), live over int(L),
* z a strict public predecessor of t outside L,
* x before z before t in p.

Apply the lemma's scan to int(L). The trigger t belongs to T
and cannot be in the interior. Thus some predecessor z is absent.
It cannot equal x since z precedes t before x in A. For the
particular basis extension above this z is a fundamental exchange
for x there. The two exchanges are witnessed in different contexts.

## An arbitrarily large separation

Take even m,k at least four. Start with three disjoint banks of
independent binary coordinates B,C,T of sizes m,m,k, respectively.
For each bank add a second basis formed by summing all coordinates
of that bank except one, omitting each coordinate once. Call the
three new banks B',C',X. These are bases since the all-ones matrix
plus the identity squares to the identity in even dimension over
the binary field. Add one final column f summing all the original
coordinates. It makes the matroid connected through its fundamental
circuit. All columns are distinct and nonzero.

Require every B before every X, every C before every T, and f last.
Take G to be all original coordinates, achievable by taking them
first. Use the order

    p = B' C' B C X T f,     H = B' ∪ C' ∪ X.

Test S = B ∪ C. Its nonpartners are exactly X. No exchange can
cross banks while f is forced last. Each new column in B' or C'
can exchange with any original coordinate in its support after
taking just the other coordinates of its bank. The comparison is
forced by G. For an X column take B,C and all of T except one
coordinate in its support. This shows that the union of the D sets of X is T. The public downset of T has rank m+k.

Any ideal spanning T has rank at least m+k. It must use a member
of X or T, or f, so it contains a full bank B or C. But both

    I = B ∪ X,    J = C ∪ T

are ideals spanning T. Their losses are B' ∪ X and C' ∪ X.
The intersection is exactly X, of size k. Thus (1) is sharp on
this test even as m grows with k fixed. This separates certificates
for one test. It is not a lower bound on optimisation.

## A prediction test for arbitrary skipped edges

Cover any subset of possible P exchanges by sorted rows. Run
[directed probes](DIRECTED_PROBES.md) and choose a surviving order
p. For each predicted winner x, let W(x) be its uncovered exchange
neighbours later in p. All these data are public. Choose b public
ideals I₁,…,I_b. Count a winner as protected if for some i,

    x is live over F(x) ∪ Iᵢ, and F(x) ∪ Iᵢ spans W(x).

If d winners are unprotected and u signed forecasts of the true
record are unresolved, then

    |H−G| ≤ d + b u.                                          (2)

For each ideal separately run the lemma's scan for protected
extra winners. The trigger must be on a covered edge since it
raises rank over the starting set. As in the [rank proof](HALL_PREREQ.md#skipping-rows-at-exceptional-labels),
use one common first extension restricted to the respective
ancestor sets. The triggers use distinct unresolved signed rows
within each ideal. Summing proves (2). If each protected winner
passes on at least a fraction ρ of the ideals, averaging improves
the second term to u/ρ. Equivalently we may choose a distribution
of ideals and require protection probability at least ρ.

For skipped labels E we may simply set aside H ∩ E and use ideals
spanning E for the rest. The unprotected winners outside E are
then those in the intersection of the losses outside E. If
evaluating against each surviving record separately we may span
only E ∩ G, since the trigger belongs to G.

Prediction, choice of ideals and evaluating the tests require
no further comparisons. With bounded b or constant ρ, expected
linear preparation and row cost, and expected d below 5n/64 by
a fixed linear margin, the [thinned repair](../repair/THINNED_SQUARE.md)
would give the general linear comparison result. A universal
preparation with these properties is still missing.

## Checks

[HallInterior.lean](../../LinearMatroid/HallInterior.lean) proves
the live candidate lemma, forced loss, extension to a maximal live
set, the equivalent interior criterion and the timed crossing.
The matching application, prediction accounting and construction
are written arguments. [The binary check](../../scripts/check_hall_interior.py)
recomputes both bases, the support exchanges and the two loss sets
for four sizes.
