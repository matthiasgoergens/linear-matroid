# Exchange loads with local ranks and no minimum message length

[Changing the matroid](PROXY_LOAD.md) forces the same packing even
after a small linear rank perturbation of a representation.

[Hidden shifts](SHIFT_LOAD.md) force linear preliminary comparisons
to choose groups making this test succeed. The same matroids have
a useful fixed pairing if the error is measured in rank.

A price in a group of m labels can cost log m bits even when the
group's position in the full order would cost log n. We can exploit
many such savings simultaneously. There is also a simpler proof of
the [load theorem](../prices/ROUTE_LOAD.md), with no minimax or rounding step.

## What a description buys

Minimise with public tie breaks. After any preliminary comparisons
choose public groups of total size O(n), allowing overlap. Include
the whole ground set if desired. Use a menu of exp(O(n)) entries.
Each entry has a finite collection of offers R of positive integer
costs c_R satisfying

    Σ_R 2^(−c_R) ≤ Cn                                              (1)

for fixed C. A private choice of entry can specify the basis and
a graph. Each offer specifies some pairs in one group and local
integer gap prices for their endpoints. On an exchange s → t at
the actual optimum it claims

    rank(s) ≤ p(s) ≤ p(t) < rank(t)

using ranks within that group, starting at one. Use only offers
whose claims hold on their specified pairs, dropping irrelevant
pairs outside the fundamental graph. The claimed pairs must be
specified independently of the truth test. Invalid offers may
simply be ignored by the analysis. The comparison algorithm does
not get the entry or know validity.

For example, each of O(n) different rows can have its own prefix
code. No need to charge for naming the row. A polynomial dictionary
of rectangles in each group of size m can use O(log₂(2m)) per
rectangle including a common local price. A single offer can also
specify different prices at different endpoints. All codebooks,
including their interpretation, are public given the entry.

**Theorem.** Fix d ≥ 1 integral and η, ε > 0. Deterministic O(n)
additional weight comparisons suffice for the following simultaneous
guarantee. Take any entry and any subgraph H of the still unverified
exchanges at the true optimum. There are at most dn edges F ⊆ H
and a set Z of at most 4εn labels such that

* |F ∩ R| < η c_R for every valid offer,
* at every vertex of F-degree below d outside Z, **every** incident
  edge of H−Z belongs to F.

In particular every vertex outside Z with at least d neighbours
in H−Z gets at least d edges in F. The sets are existential.
No lower bound of order log n on c_R is needed. When η c_R ≤ 1
the offer must miss F altogether.

## A deterministic packing argument

This part concerns arbitrary finite set systems of edges. Create
one ticket for each incidence (v,e) in H. We may take at most d
tickets at each requester v, with no repeated ticket. The two ends
may request the same edge. Count loads x_R with this multiplicity.

Choose a positive integer b ≥ 3/η. Maximise, over ticket sets T,

    |T| − 4 Σ_R w_R,       w_R = 2^(b x_R − 3 c_R),                (2)

summing over valid offers only. Even stability under insertion
and deletion of one ticket suffices. Let F be the underlying edges.

**Deletion.** Removing a selected ticket for e saves penalty
4(1−2^(−b)) Σ_{R containing e} w_R. This is at most one.
Consequently the sum at a selected edge is at most 1/2. In
particular a used offer has w_R < 1, proving the load bound.
Sum the deletion inequalities over the tickets to get

    Σ_R x_R w_R ≤ dn/2.

The key is that even the **cost-weighted** mass stays small.
If c_R ≤ b x_R, charge c_R w_R to b x_R w_R. Otherwise w_R
is at most 2^(−2c_R), so c_R w_R ≤ 2^(−c_R). Thus

    Σ_R c_R w_R ≤ (bd/2 + C)n = Dn.                             (3)

**Insertion.** At a vertex with fewer than d edges of F, one
can request any unselected incident edge e. Stability forces

    Σ_{R containing e} w_R ≥ 1/(4(2^b−1)) = a.                  (4)

This is where allowing requests from both ends helps. A popular
neighbour can never veto an insertion.

**A short cover of half a matching.** Take a nonempty matching
of edges satisfying (4). Some R hits at least the fraction
a c_R/(Dn) of it. Indeed sum (4) over the matching, interchange
the sums and use (3). Buy R and repeat on the remaining matching
until at least half the original edges are hit. Each step costs
at most Dn/a times its fraction of the remaining matching.
The sum of those fractions is at most two, since the denominator
before each purchase is at least half the original size. The
selected offers are distinct and cost at most 2Dn/a in total.

[LocalLoad.lean](../../LinearMatroid/LocalLoad.lean) checks the mass update,
deletion arithmetic, strict load cap, double count, cost-weighted
bound and weighted averaging inequality. It scales dyadic weights
to integers with a common denominator. The choice of a maximiser,
cover iteration, comparison reduction and applications are written
proofs.

## One comparison experiment

For any fixed A, there are only exp(O(n)) subsets of offers costing
at most An per entry. Indeed

    Σ_{S subset of offers} 2^(−Σ_{R in S} c_R)
      = ∏_R (1+2^(−c_R)) ≤ exp(Cn).

Each affordable subset contributes at least 2^(−An). The subset
need never be transmitted as a sequence of individual names.

Make a copy of each label in each group containing it. Order the
copies first by group ID and then by actual weight. Comparisons
across groups are free. In a group use the minimum offered price
at each winner and the maximum at each loser, among offers in the
subset claiming an incident pair. For a blank use the last or
first gap respectively. Offset local prices by preceding group
sizes. On any pair covered by a subset of valid offers, the two
new prices still separate its copies in the right direction.

Use the [price search](../prices/PRICE_CHAIN.md#3-probe-the-final-chain-once)
once on all copies with the menu of entries, basis masks and
affordable subsets, taking A = 2D/a. Adjust its constant so the
exception count is at most εn **copies**. A comparison certified
within a group is true in every completion on original labels
because each such completion induces a valid copy order.

Now take a maximum matching among the edges in H satisfying (4).
The short cover can hit at most εn of them, as each hit requires
a distinct exceptional copy. Thus the matching has size at most
2εn. Its endpoints serve as Z. Insertion proves the second
conclusion of the theorem.

## Exact optimisation criterion

Fix 0 < δ < 1. Suppose on every minor and every order one can
prepare the public groups and menu in expected O(n) comparisons,
so with fixed positive probability some entry precludes **any**
F of at most dn unverified exchanges meeting the load bounds and
giving degree at least d to (1−δ)n labels. Then exact optimisation
costs expected O(n) comparisons on every order.

Indeed take H to be all exchanges still unverified after the new
experiment. On success, after removing Z more than (δ−4ε)n
remaining labels have H−Z degree below d. Apply the
[nomination search](../prices/ROUTE_LOAD.md#3-from-too-few-choices-to-exact-optimisation)
with ε small enough in terms of d and δ. Dually, on the record
priors of that same argument, the required F must exist with
probability tending to one for every entry simultaneously, for
any one public choice of groups after preliminary comparisons.
The public groups cannot vary privately with the entry.

[Scrambled blocks](SCRAMBLED_LOAD.md) separate this criterion
from global absolute prices, even with one connected matroid.
