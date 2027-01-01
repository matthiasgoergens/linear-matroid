# Unions with large, overlapping operands

[Frame and dual frame operands](FRAME_ROUTES.md) admit a local inversion matching after projecting away a few rows. This includes graphic and cographic operands.

**Theorem.** Let M be a matroid union on n labels. Each operand may
be paving, the dual of a paving matroid, or an arbitrary matroid of
bounded size. Suppose the total size of the supports is O(n).
Then the exact minimum basis takes **expected O(n) comparisons**
on every order. The bound holds also for minors and duals at the
original size. There is no rank, overlap or depth bound.

For example, one can allocate labels to overlapping teams, with any
number of applicants per team. A team with r seats may accept every
set of fewer than r applicants but forbid certain full teams, as long
as its rule is a paving matroid. Each applicant can be assigned at
most once. Maximise the number assigned, then minimise their total
cost. A label's weight is independent of its assignment. All structural
computation is free, so the assignment itself costs no further
comparisons once the label set is known.

There are two ways to get the theorem. The first allows arbitrary
perturbations of uniform matroids. The second allows sparse symmetric
exchanges on large operands, without requiring a nearby uniform matroid.

## 1. Approximation by uniform matroids

For an operand N on s labels of rank r put

    h = max_{|X|=r} (r − r_N(X)),      L(s) = log₂(2+s).

This is also the maximum difference of subset ranks from U(r,s).
Extend smaller sets up to r, or take an r-subset of larger ones.
At most h winners change each way between the two greedy answers,
since the first r labels contain at least r−h winners of N. Equality
is possible by putting a maximising set first. This error is invariant
under duality. For paving matroids h ≤ 1.

Fix η > 0. The following budget suffices for linear comparisons
when C = O(n).

    C = n + Σ_i [s_i + h_i L(s_i)^(1+η)].

Thus rank error O(s/log₂²(2+s)) is allowed at every operand with
linear total incidence. We do not require that every circuit be long.

### Predict on m live labels

Put T = ⌈K C/m⌉ for a large constant K, α = 1/(1+η),
A = ⌈2^(T^α)⌉. On the **original** presentation replace every
operand larger than A by its uniform matroid of the same rank.
By [contraction of greedy variation](PROJECTED_VARIATION.md#2-an-immediate-consequence-for-matroid-union),
the union changes by at most 2Σ_{s_i>A} h_i ≤ 2C/T membership bits,
even if the assignments change completely. Apply the same deletions
and contractions to this proxy as to M. The bound persists by
lifting orders with contracted labels first and deleted labels last.
For a dual, reverse the order and complement.

In the proxy represent each large uniform term by one hidden bit z
with cost r[z] + Σ_x [x present, z absent] on the inputs of that
term. Minimising over z gives the uniform rank. Use the
[union representation](LOCAL_TRANSPORT.md#4-an-application-beyond-job-assignments)
around these terms. Every table now has marginal range at most one,
arity at most A and the sum of arities is O(C).

Apply the one-call argument of [large tables](ROUTE_TIMES.md#5-large-tables-with-small-marginal-changes).
For clarity, no moment condition on the widths of the retained
tables is needed here. There is one port per incidence and total
flow length O(C) since the width of a rank table is at most its size.
At the chosen scale **no table is discarded**. The defect and
long-path budgets are O(C/T), the public log degree is
O(T log₂(2+TA)), and there are O(CA) local time comparisons to encode.
Thus a prediction on the proxy costs O_η(m T^α) expected comparisons
and can have arbitrarily small constant expected Hamming error per
live label. Choose the constants accordingly. Adding 2C/T for the
proxy substitution still permits any fixed positive error fraction.

### Pay for the recursive calls

For any 0 < α < 1 and cost O(m(C/m)^α) choose a constant p > 0
with 4^α (4p)^(1−α) < 1. Aim for at most p²m expected Hamming
errors. [Four-corner repair](../repair/SQUARE_REPAIR.md#four-corners) accepts
predictions of arbitrary size and gives at most four children of
conditional expected total size at most 4pm. Recompute on each call.
Concavity gives the displayed contraction factor for the sum of
sizes to power 1−α. Hence exact optimisation takes expected
O_η(n^(1−α) C^α) comparisons including filters. Truncating the recursion
by sorting after depth j costs at most O(n (4p)^j log₂(2+n)) extra
in expectation, so finite depth suffices.

The proof also works with any proxy for each operand with the
indicated greedy error and a linear-size bounded-arity representation
by submodular terms of unit marginal range. In particular one may
use a partition matroid and charge O(h) for maximum absolute rank
error h, by [rank colours](../interleavings/RANK_COLOURS.md). The partition may be
different at every operand.

### The same argument inside a network

One may start with **any** presentation of a matroid rank by a
submodular minimum. Suppose the input labels x appear only in the
penalties [x present, z_x absent], one per label. Allow arbitrary
sharing of the hidden bits. Besides the operand ranks, allow O(n)
integer submodular tables of bounded arity and marginal range at
most one. Subtract the projection's value at the empty input.

The conclusion of §1 is unchanged. Indeed each substituted and
projected cost remains an integer submodular function, and each
visible marginal lies between zero and one by testing the same
hidden choices at two inputs differing by a single label. After
normalisation this gives a matroid rank. Variation contracts under
projection and the extra tables add O(n) ports. This permits
interactions among the hidden variables beyond a matroid union.

The [Lean theorem `UnionRoutes.projected`](../../LinearMatroid/UnionRoutes.lean)
handles all uniform substitutions together. For a term evaluated on
a hidden subset X its local error is

    min(|X| − rank(X), quota − rank(X)).

The two arguments increase and decrease respectively. The theorem
bounds both directed variations of the projected difference by the
sum of local errors, assuming the rank growth inequalities, the two
joint submodularity hypotheses and attained minima. It does not
require distinct or disjoint supports.

## 2. Symmetric exchanges in place of approximation

On each operand of support size s consider any two bases I,J.
Put X = I−J and Y = J−I. Join a in X to b in Y if **both** I−a+b
and J−b+a are bases. Use the following maxima over basis pairs.

* d is the largest number left unmatched on one side by a maximum
  matching. Thus d = 0 means ordinary base orderability.
* u is the largest k for which some k by k submatrix on X,Y has
  fewer than k²/2 edges. Use zero when none exists.

Both parameters are minor monotone. Lift the two bases by the
same basis of the contracted set and the same completion after
restriction. Every exchange between differing labels is preserved
in both directions. For the reverse implication, independence
together with the contracted basis already suffices.

For paving or dual paving at most 2k entries of such a square are
missing, since each fundamental circuit misses at most one basis
member in the paving orientation. Thus u ≤ 3. Moreover d ≤ u by
considering the unmatched vertices of any maximal matching.

**Second theorem.** For fixed η > 0 the following budget also
suffices for expected linear comparisons when C = O(n).

    C = n + Σ_i [ s_i + d_i L(s_i)^(1+η) + u_i L(L(s_i))^(3+η) ].

A failed symmetric matching can force us to learn hidden times.
A sparse square can force us to consider more possible partners
even when a perfect matching exists. We pay different rates for them.

### Integral routes on the original union

Take a minimiser U in the matroid union rank formula at the full
ground E. Every basis G contains E−U and on U splits into bases I_i
of N_i restricted to U, since

    |G| ≤ |E−U| + Σ_i |I_i| ≤ |E−U| + Σ_i r_i(U) = r(E)

for any independent colouring restricted to U. Fix a canonical such
colouring for each G. Work on U henceforth, with ranks restricted
accordingly. All labels outside U are coloops.

For a strict order P with optimum G, define tight sets by

    Σ_i r_i(S) = |G ∩ S|.

Each summand dominates |I_i ∩ S|, so equality holds separately.
Tight sets are closed under union and intersection by submodularity.
For each prefix X of P on U take the largest tight subset. It contains
every loser in X. Indeed a minimiser W ⊆ X in the union formula gives

    |G ∩ X| = |X−W| + Σ_i r_i(W) ≥ |X−W| + |G ∩ W| ≥ |G ∩ X|.

Let p(v) be the first prefix index at which v belongs to this
largest tight subset. Thus p(v) ≥ P(v), with equality for losers.
Equivalently it is the latest position in the intersection of all
tight sets containing v. These prerequisite sets are known given G.
In particular p is weakly increasing on **every** local exchange
a → b at I_i. A tight set containing b but missing a could not
remain tight in that operand. Hence sorting by p with ties favouring
I_i gives local greedy basis I_i.

Do the same for Q,H,J_i,q. In each operand match some of I_i−J_i
to J_i−I_i. Use either of the following rules.

1. Any partial symmetric exchange matching. Its arcs go weakly
   forward in p and backward in q.
2. A full [inversion matching](../exchanges/INVERSION_MATCH.md) between the two
   local greedy orders just described, with public final tie breaks.
   It has the same weak inequalities. Its arcs may fail exchange.

Pair common local members to themselves. Each label has at
most one outgoing and one incoming arc over the whole union because
the colour classes are disjoint within each basis. Complete partial
matchings arbitrarily and mark the added arcs as failures. Following
arcs from G−H gives vertex-disjoint paths ending at H−G. Drop paths
using any failure. Every remaining path x to y satisfies

    P(x) ≤ p(x) ≤ p(y) = P(y),      Q(y) ≤ q(y) ≤ q(x) = Q(x).

Both visible inequalities are strict by distinctness. A path may
visit an operand several times. We never perform all its local swaps.

For a path consisting entirely of symmetric exchanges, the endpoints
even exchange at both global bases. If G−x+y is dependent on the core,
a minimiser W inside G−x+y has to contain y and be tight for G by the
same rank calculation (rank is |G|−1 on the core). Propagate membership
backwards along the path to force x into W, impossible. Reverse for H.

### Sparse public links for large operands

For integer T ≥ 1 there is a public undirected graph of degree at most
2048 T² on the s labels such that for **every** basis pair the symmetric
exchanges in this graph have a matching missing at most

    u + s/T

labels per side. The graph depends only on the unweighted operand.
It also works on restrictions by lifting bases.

Indeed use the undirected union of 1024 T² independent uniform
permutations (join each element to its image). Consider a particular
basis pair and k by k square with k ≥ s/T and at least k²/2 good entries.
At least k/3 rows have at least k/4 good columns. Expose the images
of ⌈k/8⌉ such rows in a permutation. At each exposure fewer than k/8
columns have gone, so the conditional chance to hit is at least k/(8s).
The chance of missing throughout all permutations is at most

    exp(−1024 T² k²/(64s)) ≤ exp(−16s).

There are at most 16^s choices of the two bases and the two subsets.
Some graph hits every such square. Find it by free enumeration.
In any maximal matching on the allowed symmetric edges, the unmatched
square cannot have size both greater than u and at least s/T.

### Three scales in one prediction

Set T = ⌈K C/m⌉ as before for the second budget, and put

    a = 1/(1+η),    b = 1/(3+η),    γ = max(a,3b) < 1,
    A = ⌈2^(T^a)⌉,                  R = ⌈2^(2^(T^b))⌉.

Increase the constant K to make R ≥ A. Use the original support sizes
for these decisions. Lift an order on a minor by putting contracted
labels first and deleted labels last in fixed orders. Winners outside
the live labels are fixed by the two fixed segments and the set
of live labels. Thus all differences between lifts are live.

* For s ≤ A use full inversion matching.
* For A < s ≤ R use a maximum symmetric matching. At most C/T
  failures occur in total by the d term.
* For s > R use the sparse links. At most 2C/T failures occur by
  the u and incidence terms.

Ignore paths through labels of incidence degree greater than T, and
paths longer than T. As the paths are vertex disjoint this costs at
most 2C/T more. Hence 5C/T losses suffice.

For the [prediction lemma with hidden graphs](ROUTE_TIMES.md#1-which-graphs-the-predictor-actually-needs)
take D joining distinct live endpoints of public walks of length ≤ T
using just these degree bounds, arbitrary local steps up to size R and
the sparse links above R. Include inactive labels as intermediate
vertices. Then the logarithm t of maximum degree (rounded up and at
least one) is O(T log₂(2+T R)). For the hidden graph on P accept
winner-to-loser pairs along such walks if each step

* on a small operand goes weakly forward in p,
* on a larger operand is an exchange at its canonical I_i in the
  direction from a member to a nonmember.

The resulting pairs are strictly forward in P, and all surviving
paths work simultaneously in this graph and in reverse for Q.
Common local members' loops need never be traversed. Reverse and
transpose for dual calls.

Given G the only extra data needed are local weak comparisons of p on
small operands. The [time histogram](ROUTE_TIMES.md#2-a-small-description-of-all-local-time-comparisons)
uses at most AC union-maximum tasks. A task touching the fixed suffix
or entirely in the fixed prefix has a known answer. Otherwise omit
its prefix labels and use the histogram on m live labels. This costs
O(m log₂(2+AC/m)) = O_η(m T^a) bits. The overlap cost
O(m log₂³(2+t)) is O_η(m T^(3b)). With sufficiently large K, the
prediction lemma therefore gives any fixed positive expected error
fraction at comparison cost O_η(m T^γ). Apply the same four-corner
calculation with γ in place of α.

## 3. A dense incidence variant

The reuse of the same operand along a path is important if one assumes
only ordinary base orderability. We can also replace linear incidence
by a bound on the tails of the degrees.

Work on the core U from §2, dropping local loops and zero-rank
operands. Let s_i,d_i refer to these residual operands, let a_x
count supports containing x, and let

    w_i = max_{S ⊆ support i} (r_i(S) + r_i(complement of S) − r_i(support i)).

Write W(s) = L(L(s))^(3+η). Another sufficient budget for exact
expected linear comparisons is

    C = n + Σ_x W(a_x) + Σ_i [w_i W(s_i) + d_i L(s_i)^(1+η)] = O(n).

In particular for **ordinary base-orderable** operands the last term
vanishes. The argument also applies to sparse matching with rank-one
operands and permits some very high degrees. For instance one may have
n/W(n) jobs with arbitrary neighbourhoods within a pool of n/W(n)
slots, and bounded degree jobs and slots elsewhere. Even if those
neighbourhoods have size proportional to the pool, both sums fit.
The jobs need not be known to be assignable if the objective is maximum
cardinality followed by minimum price of the occupied slots.

Use the same T,A,R as in §2. For s_i ≤ A use inversion matching.
For A < s_i ≤ R use maximum symmetric matching. For s_i > R
drop all nonloop steps through the operand, without sparsifying.
Their number is at most w_i since

    |I_i−J_i| ≤ r_i(I_i) + r_i(complement of I_i) − r_i(support i).

This loses at most C/T paths. So does the symmetric deficiency
on intermediate operands. Drop paths visiting a label with a_x > R,
then those longer than T. Vertex disjointness bounds the two losses
by C/T each. Public walks now have at most R² choices per step.
Thus t = O(T log₂(2+R)), giving the same overlap cost as before.

Although there need not be linearly many incidences, there are at most
n nonzero operands, since their ranks on U sum to the rank on U.
The time histogram therefore uses at most n A² tasks, still costing
O_η(m T^a) bits. This proves the bound by the same prediction and
repair calculation. The two tests for the largest operands in §§2–3
can also be mixed, paying the actual chosen error budgets.

## Scope

No statement here gives a linear bound for arbitrary matroids. Taking
one arbitrary operand can violate both budgets. The input size here
counts labels for comparisons, and incidence restrictions enter only
as hypotheses. These are not bounds on machine time.

[Lean](../../LinearMatroid/UnionRoutes.lean) verifies the bound on both
directed variations of the uniform gap (take a = nullity and b =
remaining rank), the saturation arithmetic, propagation through local
exchanges given tightness implications, and reversal at visible
endpoints given the weak time inequalities. The graph existence and
the full comparison analysis above remain written proofs.

Run `python3 -B scripts/check_union_routes.py` to check the structural steps.
The test enumerates feasible colourings by dynamic programming and
checks the two-order construction on 10,000 random pairs of orders
of small binary unions. It includes routes revisiting operands,
local symmetric deficiencies and inverted endpoints that do not
exchange symmetrically. It also checks uniform substitution using
the nonloop support for each operand. This is a test of the lemmas,
not an implementation of the prediction game.
