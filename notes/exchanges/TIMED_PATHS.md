# Reserve one vertex of each path

[Two marks per timed path](MULTI_RESERVE.md) gives a sharp half
guarantee for disjoint marks. Keeping every path instead gives
independent layers with a geometric tail. Fully disjoint timed
paths can still carry rank at least the number of live tests.

The [scan bound](SCAN_CREDIT.md) gives e live tests. Each needs a
path to an outsider, avoiding the labels already available at that
test. Ordinary disjoint paths can change windows along the way.

**We can respect every window and get distinct endpoints.** In fact
process the tests backwards. After seeing each path, reserve *any*
one of its vertices. The next paths avoid all reserved vertices,
and the reserved set is independent over the starting prefix.
We can use this to ignore all conflicts between different strong
components in a rank bound below.

Requiring the entire paths to be disjoint fails even on five labels
per surviving shore. The example at the end uses the actual loss
and win certificates.

## The backwards construction

Work in any finite matroid. Each label z in D has a set L(z)
spanning it, all members strictly earlier than z in a fixed order Q.
We have tests (Tᵢ,xᵢ) with xᵢ not spanned by Tᵢ and

    T₁ ⊇ K₀,      Tᵢ ∪ {xᵢ} ⊆ Tᵢ₊₁.

Start at xᵢ and repeatedly follow an arc z → u with u in L(z)
until outside D. Require every visited label to be outside Tᵢ.

Suppose we have reserved a set R on later paths, independent over
Tᵢ ∪ {xᵢ}. This holds initially with R empty. Then xᵢ increases rank
over Tᵢ ∪ R. Indeed adding R still raises rank by |R| over the
smaller Tᵢ, and we can subtract the two rank equalities.

Keep this prefix Tᵢ ∪ R fixed. From any vertex increasing rank over
it there is a next vertex with the same property unless we have
already left D. Otherwise the support is spanned, hence so is the
current vertex. Strict descent in Q guarantees termination. Every
visited vertex increases rank, so **any** choice v on this path
makes R ∪ {v} independent over Tᵢ. This reestablishes the invariant
for the next earlier test. It also gives independence over K₀.

In particular one can choose the first step, the endpoint, or a
vertex on a prescribed cut crossed by the path. These are separate
choices. The proof gives no simultaneous guarantees for two
reservations per path.

## A matching bound from internal conflicts

Use the [credited scan](SCAN_CREDIT.md) with its notation. Test all
W, including W ∩ N. For each x in D take the loss support L(x) of
[the two-certificate test](CONFLICT_SCAN.md). It does not need the
win assumption. Write B(j) = {j} ∪ F(j) for the labels forbidden
through win test j. Here B(j) denotes a set, not the matroid B.

On W draw an arc j → x for distinct labels if either

* x belongs to F(j), or
* x belongs to D and L(x) meets B(j).

Take the strongly connected components in topological order. Within
each component use increasing P. This order respects all arcs of
the first kind because F(j) follows j in P. Thus the prefix T(x)
obtained by excluding all still pending B(j), including B(x), is
nested as required. In particular after testing x, x is available
at every later test.

Let C(x) be the component of x. Make a bipartite graph with sources
W ∩ D. Give x the possible witnesses

    H(x) = L(x) ∩ (D ∪ S) ∩ ⋃_{j in C(x)} B(j).

**The live sources have distinct witnesses independent in A over
K ∪ N.** Use the backwards construction with starting set K ∪ N and
prefixes T(x) ∪ N in A, restricted to live tests. Reserve the first
step z of each path. It must be in D ∪ S since K ∪ N is unavailable.
It belongs to B(j) for some pending j. If j differs from x the
second arc rule puts j no later than x in component order. Being
pending puts it no earlier. Hence j is in C(x).

Write m for the maximum size of a matching into these witnesses
whose right endpoints are independent over K ∪ N. Thus

    |S| − |N| ≤ 2w + m − (|N| − r_{A/K}(N)).

An upper bound for m is the minimum, over subsets Z of the sources,
of the number of sources outside Z plus the rank of the union of
H(x) for x in Z after contracting K ∪ N. This follows by counting
the matched sources in the two parts. No representation is needed.

**Singletons.** When C(x) is a singleton, z is in F(x) since
the loss support excludes x. It cannot be in Y, since a common
Y witness would be an allowed inversion in the Hall rectangle.
It cannot be in W either. Otherwise x → z by the first rule and
z → x by the second. Thus singleton tests need distinct labels in
D − W preceding the test in Q and following it in P. All are X
winners of the same Q scan after deleting S, by restriction.

For example, delete b tests to make the graph acyclic, still using
the original certificates. The shortened scan adds b to the bound
since it has b fewer tests. If Z₀ is the X winner set of that Q scan,
all witnesses belong to (Z₀ ∩ D) − W or to the b deleted labels.
We obtain the simpler bound

    |S| − |N| ≤ 2w + 2b + |(Z₀ ∩ D) − W|.

As usual apply bounds for all target-free rectangles and add t for
the initial reduction. These parameters are not yet bounded in
general. The test concerns possible orders, not a procedure for
learning them.

## Why disjoint timed paths fail

Here is a binary example. Let X = {p,x,y,a,b}, Y = {g,h,d,f,e}.
Use the following X coordinates in the Y basis, with addition mod 2.

| label | A | B |
|---|---|---|
| p | g | g+h |
| x | d+f | d |
| y | h+d+e | h |
| a | h+d | g |
| b | h | g |

To realise both fixings give each X label z a private coordinate
j_z. Take Y and these five coordinates J as the second full basis.
The full vector of z is its B row plus j_z. The first basis is X
together with the five labels i_z whose vectors are z plus its A
row. Contracting I gives the displayed A, so the first basis is
indeed independent. Use

    P = I, p x y g a b h d f e, J
    Q = J, h g p b d a f x e y, I.

The full supports precede the outsiders in the respective orders.
Remove I and J. Y wins under Q in A. The reversed rows are the
pairs pg, xf, ye, ad, bh. The only target is pg. Take S = Y, N = {p}.
The B winners on the X side are p,x,y. The two live tests in P order
are x,y. The allowed vertices outside each prefix including N are

    x : x y a b h d g
    y :   y a b h   g.

The loss supports are L(x) = {a,b,f}, L(y) = {a,e}, L(a) = {b,d},
L(b) = {h}. Thus the complete lists of timed paths are

    x : xad, xbh, xabh
    y : yabh.

Every choice intersects. Distinct endpoints are possible via xad
and yabh. In the union graph xbh and yad are disjoint, but d is
unavailable at y's test. This separates the path statements only.

## Verification

[Lean](../../LinearMatroid/TimedPaths.lean) proves the descent, backwards
reservation with full rank gain, and component and singleton
implications given an order respecting component numbers. The
matroid application and example above are written arguments.
Run `python3 -B experiments/timed_paths.py` for the full binary
example and `python3 -B experiments/two_hop.py` for 7,500 rectangle
checks on 2,500 seeded binary instances. The latter recomputes the
component order and tests first-step and endpoint reservations.
