# Credit the other side of a Hall obstruction

[Reserve one vertex of each path](TIMED_PATHS.md) respects the
individual scan windows and gives independent representatives.
The resulting rank bound ignores conflicts between strong components.
A binary example rules out full disjointness within the windows.

Can the [shared blockers](CONFLICT_SCAN.md) always be paid for with
O(k) rank after k exceptions? **No.** Six exceptions in a binary
matroid can require arbitrarily large rank even for the unique
maximum-deficiency rectangle. But we can cancel the entire charge
on that family. The improved test also identifies the *minimum*
extra rank needed for a fixed sequence of win certificates.

## A free contraction

Use the same reduction and notation as in the [scan](CONFLICT_SCAN.md).
In particular A and B are the two fixings of a common matroid M,
R is the restriction to U = X ⊔ Y, and w = r_R(U) − n ≤ k.
For a target-free rectangle D × S put

    N = X − D,     K = Y − S,     deficiency = |S| − |N|.

Move K first in P. Let W be **all** X winners in B on this order,
including those outside D. Then |W| ≥ |S| − w by the previous
argument. Construct the win certificate F(x) from the earlier scan
for every x in W. This construction did not use membership in D.
In particular F(x) avoids K, follows x in P, and

    U − (F(x) ∪ {x}) does not span x in B.

Test W in increasing P order. For each test x put

    T(x) = U − ⋃_{j in W, P(j) ≥ P(x)} (F(j) ∪ {j}).

These are the largest possible predecessor sets for this list of
certificates. Each contains K, and T(x) ∪ {x} lies in every later
set since all F(j) follow j. Every x increases rank over T(x) in B,
hence also in R.

**Contract N in A for free in the deficiency bound.** Count a test
as live if x increases A rank over T(x) ∪ N. Write e for the count.
Then

    |S| − |N| ≤ 2w + e − (|N| − r_{A/K}(N)) ≤ 2w + e.

In particular if for every rectangle one can make e ≤ b, at most
t + 2w + b pairs are lost including the t set aside by the reduction.
The calculation even works for *any* ordered tests and certificates
with the same nesting, number of tests, and R rank increases.

**Proof.** As T grows from K to U, the potential

    r_M(T ∪ I ∪ N) − r_M(T)

never increases. Here I is contracted to obtain A. Every nonlive
test spends one by the R increase. The total drop is w + r_{A/K}(N),
since K is independent in A and R. Thus

    |S| − w ≤ |W| ≤ e + w + r_{A/K}(N).

Rearrange. In the earlier count we retained only W ∩ D, effectively
dropping the credit |N − W|. Here the tests in W ∩ N spend rank
automatically and the entire N is available for every other test.

## Exact cost and paths

If we further contract C in the loss tests, and this suffices to
make every test nonlive, then

    r_{A/(K ∪ N)}(C) ≥ e.

Indeed the marginal rank of C along the chain T(x) ∪ N drops by
one at each previously live test. Equality is attained by taking C
to be the live labels themselves. This optimises the payment with
the win certificates and their order fixed. It also suffices to
consider the maximal T(x) above, since smaller predecessor sets
can only make more tests live.

To see what a large e requires, construct the [loss supports](CONFLICT_SCAN.md)
L(z) for **every** z in D, including nonwinners in B. Draw arcs
from z to L(z), always decreasing in Q. For each live x, look for
paths starting at x staying outside T(x) ∪ N and ending in S.
All internal vertices belong to D.

**Any set C hitting all these paths has rank at least e after
contracting K ∪ N in A.** Suppose some test still increases rank
after paying C. Over its fixed prefix T(x) ∪ N ∪ C, one of the
members of L(x) must also increase rank since L(x) spans x.
Repeat at that member if it is in D. Strict Q descent forces an
exit, and that exit belongs to S because the prefix includes K
and N. This gives a path avoiding C, a contradiction.

In particular there are e vertex-disjoint paths from the live
labels into S in the **union** of their path graphs. Every vertex
separator hits the original paths, so apply vertex Menger with
unit capacities including endpoints. Paths in the union may
switch between different tests' windows. We do not claim that
the disjoint paths respect the original individual windows.
For an individual path the endpoint y belongs to some F(j) with
P(j) ≥ P(x), so P(x) ≤ P(j) < P(y) and Q(y) < Q(x).
Thus each live test needs an actual inversion. Its paths can
traverse other rows before reaching that inversion.

## Six exceptions force many old blockers

Take m ≥ 2 over the binary field. Use labels

    X = a₁,…,aₘ, b₁,…,bₘ, p,q
    Y = c₁,…,cₘ, d₁,…,dₘ, e,f.

Take Y and three more labels h₀,h₁,h₂ (set J) as coordinates.
Sums below range from 1 to m. In the full matroid put

    p = Σ cᵢ + h₀,       q = h₂,
    bᵢ = dᵢ + f + h₁,    aᵢ = cᵢ + p + bᵢ.

Add the three labels I given in order by

    h₀ + Σ cᵢ + e,     h₁ + f,     h₂ + f + Σ dᵢ.

In B contract J and delete I, so the displayed X formulas lose
their h terms. In A contract I and delete J. Then

    p = e,    q = f + Σ dᵢ,    bᵢ = dᵢ,    aᵢ = cᵢ + p + bᵢ.

Thus X and Y are bases in A and the two full complementary bases
are I ∪ X and J ∪ Y. Use these orders, taking groups by index.

    P = I, a, b, p, q, c, d, e, f, J
    Q = J, d, f, e, b, c, p, q, a, I

The full P basis comes first. Every support in the full Q basis
precedes its outsider. Y also wins in A under Q, so the one-sided
reduction removes exactly I and J. The restriction spans the three
extra coordinates using p,b₁,q and Y, so w = 3.

In A the reversed rows at X are {a,p,c,e} and {b,q,d,f}, using
group notation. The links bᵢ to cᵢ do not reverse. In B all
exchanges at Y reverse. The columns are one large component and
the two singletons e,q. Indeed f links all b and d, p links all
c, and the a labels link the groups since m ≥ 2.

The target graph consists of complete bipartite graphs

    {a,p} × {c},       {b} × {d,f},

and isolated e,q. Its unique maximum-deficiency rectangle has
S = {d,f,e}, N = {b}, K = {c}, and deficiency two. Including
any c costs all m+1 neighbours for at most m gains. The second
block contributes one only by taking all d and f, and e contributes
one more.

In B after moving K first, the a labels are independent modulo K
with coordinates dᵢ + f, and every other X is then spanned. So
W consists of all a. For test aᵢ the original L list contains bᵢ,
since after deleting d,f the Q scan takes e,b,c,q and
aᵢ = cᵢ + e + bᵢ. The F list contains bᵢ as well, since the win
test promotes c,e and modulo these labels aᵢ and bᵢ are parallel.
Thus every test has a self-conflict. Any single payment removing
all self-conflicts from the original lists must contain every bᵢ,
of rank m in A over K. This lower bound concerns those lists and
the standard starting set K.

In the new test every bᵢ is already in N. The only remaining
requirement besides cᵢ is e, which lies in no F list since e was
promoted. Hence **the exact extra cost is zero**. The resulting
bound is constant, though the target graph gives the sharper
answer two directly.

## Verification and limits

[Lean](../../LinearMatroid/ScanCredit.lean) checks the chain budget, the
minimum extra payment including attainment, the credit arithmetic
and the descending path lemma. The choice of the chain from the two
bases, Menger application and construction are written arguments.
Run `python3 -B experiments/scan_credit.py` to verify the family
from its full matrices, including exhaustive checks of the unique
extremiser through m = 5. Run `python3 -B experiments/two_hop.py`
for 7,500 random-instance rectangle checks across 2,500 refits.

The new bound can still be large. We lack a universal bound on
the remaining live tests or a way to arrange the comparison
transcript so that few such tests are needed.
