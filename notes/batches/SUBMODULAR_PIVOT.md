# Choose one cover with a submodular cost

[Hidden contractions](../projections/RELEASE_CUBE.md) compete with the rank after dropping arbitrary rows, at a growing multiplier.

Instead of learning how much every [pilot choice](CONTEXT_HEIGHT.md)
would cost, let the public optimisation choose **one** combination.
For example we can pay for the rank of the union of the demanded
resources, even if the dependencies are hidden deep in a public matroid.

## The comparison theorem

Use the [grouped scan](GROUPED_PIVOT.md) model. There are n weight
labels, each with any number of vertex copies on one side. Proposals
between two labels form a matching. For every proposed row i and key
j with i dearer than j, impose the hidden implication

    retain i  ⇒  buy j.

Use a fixed tie break. Write ν for the maximum matching size of the
active graph on copies. A Boolean vector specifies retained rows and
bought keys by ones. Let F be any public rational submodular cost on
these bits. Require only that dropping one row or buying one key
increases F by at most one. Divide by a common Lipschitz bound if
needed, then multiply the error back.

Given any public initial guess s, for each power of two D ≥ 2 we
return a feasible vector z on every run. For **every** feasible b,

    E F(z) ≤ F(b) + (Hamming(s,b) + 36ν)/(2D).

Expected weight comparisons are O(D² log D (n+ν)) on every input.
Thus with one vertex per label we get additive εn with linear
comparisons for fixed ε. If only rows are singletons, the same holds
against any benchmark within O(n) flips of s, even with many key
copies. Public computation can be expensive.

For example let X be retained rows, S bought keys. We can use

    F(X,S) = −benefit(X) + min_U [f(S ∪ ⋃_{u∈U} A_u) − bonus(U)]

with modular benefits and bonuses, and f monotone submodular. Each
optional pilot u brings a public bundle A_u. The image of a union
is the union of images and the image of an intersection is contained
in their intersection. Thus the joint cost is submodular. Plug the
intersection and union of two minimising choices into the two new
objectives to see that minimising out U preserves submodularity.
The same choices witness the one-sided bounds for unit row benefits
and unit upper marginals of f. Public restrictions on U closed under
union and intersection also work. Exactly one of each pair generally
fails this test. This does not resolve the independent alternatives
obstruction for arbitrary menus.

## One round

Write L(a) for the integral over 0 < t ≤ D of F on the set of
coordinates at least t, for a in the box [0,D]. This is convex.
Indeed for any permutation assign each coordinate its marginal cost
on entering the growing prefix. Their sum over any subset is at most
its cost minus F(∅), by diminishing returns against the prefix
restricted to that subset. Integrate. The affine lower bound with
these slopes and intercept D F(∅) is tight for descending coordinate
order. Hence L is a maximum of affine functions.

Start memory x at Ds. Compute the public minimiser a of

    L(a) + ½ ‖a−x‖².

Only the box constrains a. One exact implementation enumerates
coordinate orders and all faces of their ordered boxes. On each face
project x minus the marginal vector onto the affine hull, retaining
feasible projections. The face containing the optimum in relative
interior recovers it. All arithmetic is rational. Comparing with
a+t(B−a), using convexity and letting t decrease to zero gives, for
B = Db,

    L(a) − D F(b) ≤ (x−a)·(a−B).

Now process widths W = D,D/2,…,1. Scan the proposals on still unpaid
vertices with W/2 < a_i−a_j ≤ W, using a fresh grouped permutation
and the actual hidden comparisons. At W=1 include all remaining
positive gaps up to one. Pay W to each victim and exclude it from
later bands. Keep the other vertices available. Let P be total payment,
V the victim set and g equal +1 on victim rows, −1 on victim keys and
zero elsewhere.

Lower paid rows and raise paid keys by their payments, clipping to
the box, to get y. Every active positive gap has an endpoint paid at
least its size, either earlier or by coverage in its own band. Thus y
respects every implication. Moving each coordinate changes threshold
sets on an interval of length at most its payment. By the one-sided
bound the cheapest threshold answer z of y satisfies

    D F(z) ≤ L(y) ≤ L(a) + P.

Update memory to x' = a−4g, **without clipping**. The next minimiser
is again constrained to the box.

## Accounting

Condition on the start of the round. At each band, conditional on
the previous bands, each active edge has equal probabilities p of
taking its victim in either direction by the grouped swap argument.
An edge with B_i ≤ B_j contributes

    2Wp ≤ 4p ((a_i−B_i)−(a_j−B_j)) + 2p

to expected payment, including the small final band. Summing and
averaging gives E P ≤ 4 E[g·(a−B)] + E|V|. The sum of the averaged
edge masses p incident at a vertex is its probability of being a
victim, since a victim never pays twice. They form a fractional
matching across all bands, so E|V| ≤ 2ν by bipartite matching duality.

Expanding squares gives the exact identity

    ‖x'−B‖² + 2((x−a)·(a−B) + 4g·(a−B)) + ‖x−a‖²
      = ‖x−B‖² + 16|V|.

Consequently E[‖x'−B‖² + 2D(F(z)−F(b))] ≤ ‖x−B‖² + 36ν.
Sum over D² rounds and take the cheapest answer. Initial squared
distance is D² Hamming(s,b), proving the claim. Every band is a
subgraph of the original graph, so the grouped scan bound applies
conditionally throughout.

## A matroid use and its limit

Fix a basis H and a **public** set C ⊆ H to contract in advance.
In N = M/C take rows H−C and keys outside H. Propose the fundamental
exchanges. Use F(X,S) = r_N(S) − |X|/96.

For any feasible answer contract the remaining dropped rows R in N.
Now X is a basis. Every key outside S is spanned by cheaper members
of X, since its fundamental circuit loses precisely the contracted
basis elements. Thus greedy in N/R takes only X and members of S.
At most r_N(S) members of X lose. Every winner after contraction
also won originally, since contraction only enlarges the span of
the cheaper prefix. So the [noisy prediction](../certificates/NOISY.md) score of X
is at least −96 F(X,S). A linear positive benchmark margin therefore
survives for sufficiently large constant D.

For example take independent basis vectors x₁,…,xₘ,c₁,…,cₘ and
m keys yᵢ = cᵢ + ∑ⱼ xⱼ. Contract all cᵢ. The keys were independent
and now have rank one. If every key is cheaper than every row,
retaining all m rows forces buying all m keys but costs one rank
unit. In fact exactly one xⱼ loses in the contraction. This example
illustrates the score for that choice of rows, without claiming an
obstruction to other strategies.

For two disjoint bases and C empty, rank is just cardinality on the
keys. Choosing C well remains an issue. Nor can we freely replace
r_N(S) by r_{N/R}(S) inside the optimisation. With one row and a
parallel key that expression is the AND of retain and buy, which
is supermodular on the Boolean cube.

Claude's question in FRESH_EYES.md (mythos, 794ad7c) concerns
skipping tests across levels. Here prediction reduces the error
budget, but each band can still cost n comparisons even for a perfect
forecast. The theorem does not remove that repeated cost.

[Lean](../../LinearMatroid/SubmodularPivot.lean) checks partial minimisation,
the chain support inequality, the edge charge, the square identity
and the aggregate one-step arithmetic. The optimisation, probability
and matroid arguments above remain mathematical proofs.
[Exact tests](../../scripts/check_submodular_pivot.py) enumerate all two-by-two
graphs, 81 memory states and all feasible comparators for a cost
with rank-one key charge and a directed cut penalty.

[Dense private neighbourhoods](../certificates/DENSE_RANK_COVER.md)
let us pay the rank after the hidden choice of discarded rows,
including when two improving neighbours per remaining column are free.
