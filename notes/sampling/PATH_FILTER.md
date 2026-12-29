# One excluded sum of circuits suffices for deterministic filtering and optimisation

[Connected witnesses](MIXED_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when no direct-sum minor has t small connected components
each containing both a long circuit and a long cocircuit.

**Theorem (written proof).** Fix k ≥ 2. Let t ≥ 1 and suppose a matroid
on n elements has no minor equal to the direct sum of t circuits of
size k+1. An exact minimum basis takes deterministic worst-case

    O_k(n log₂(2t))

weight comparisons. The same holds with the circuits replaced by
rank-one classes of size k+1, by reversing order and dualising.
Only one exclusion is needed. All structural computation is free,
including enumeration of large menus. Break ties publicly.
For k=1 see [parallel pairs](UNIFORM_FILTER.md).

This extends [four-element circuits](FOUR_FILTER.md) to every fixed
size. The earlier [randomised result](../prices/CIRCUIT_PRICES.md)
could use a random sample and expected linear set maxima. Here we
choose a sample that works simultaneously on all orders consistent
with a preliminary comparison transcript.

The difficulty is a challenger that beats just a few members of
its fundamental support. It might be one of many challengers to
one basis member. We use an early challenger to **shorten the lists
of later challengers**. When many different lists survive, we can
arrange some of them along a path that forces a long circuit.
The same path gives a weight interval for pricing a whole group.

## 1. What a low-rank filter needs

Let r be rank. Fix any prospective basis F. For a nonloop y outside
F let N(y) consist of the basis elements exchangeable for y. Write
b(y) for its dearest member. A bad partner is a member dearer than y.
A challenger has at least one bad partner. All other outsiders lose
globally by their fundamental circuits, as do loops.

We give a deterministic procedure supplied with F that uses
O_k(n log₂(2t)) comparisons. It designates some challengers as targets,
keeps at most C_k r additional challengers, and certifies that every
global winner is in F or one of these two sets. There is also a
public menu of O_k(n log₂(2t)) **bits** describing simultaneous prices
for all targets, over every possible F and order. A valid price is
an integer satisfying

    pos(y) < P(y) ≤ pos(b(y)),                                  (1)

where pos starts at one. We never query numerical positions.

These two properties suffice by [the hitting argument](FOUR_FILTER.md#3-choose-a-sample-and-read-the-bad-partners).
Before knowing F, use the insertion and row probes on the menu to
obtain public upper bounds U(y) on a sorted chain, allowing infinity.
For every F and completion all but n/32 targets have U(y) ≤ b(y).
The core of **all** nonloop outsiders with U(y) ≤ b(y) consists of
challengers. Its description uses just F, counts of support maxima
and a prefix length in public U order per maximum. There are at most
binom(n,r)^3 possible cores, independently of the larger price menu.
When 0 < r ≤ n/65536 choose at most n/8 labels hitting every core of
size at least n/8 and adjoin a basis. Solve the sample recursively.
Its optimum F cannot have a challenger in the sample, hence has fewer
than 5n/32 targets. Run the procedure with this actual F and solve
the retained restriction. Section 7 accounts for both solves.

**Encoding convention.** Every deterministic part of the supplied-F
procedure can be replayed from a mask for F and one bit per comparison
outcome. Structural searches use fixed tie breaks. Thus it suffices to
bound its comparisons to encode all groups, witnesses and choices.
Absolute prices are extra and must be encoded separately. No candidate
basis or transcript is supplied to the actual sample chooser.

## 2. Effective partners

Find the k dearest support members of each outsider, or all if fewer,
and compare them to the outsider. Use k [parked extrema](../batches/PARKED_EXTREMA.md)
calls. After removing j previous answers per query, the private-star
exclusion parameter is at most (2j+1)t. Indeed any family with k
private keys each in the trimmed graph has at most j outgoing conflicts
per query with other private sets on restoration. Every induced
subgraph has average undirected degree at most 2j, so greedy independent
set extraction keeps at least a 1/(2j+1) fraction. In the original
supports t such stars would give the forbidden minor by contracting F
outside the private sets and restricting to the witnesses. Their
ranks add since the retained basis elements are independent.

Target every challenger with at least k bad partners. The same
[query interval menu](../batches/PARKED_EXTREMA.md#how-to-get-the-menu)
in reverse order gives a price between the kth dearest and dearest
support members, meeting (1).

For every remaining challenger y we know its ordered set S(y) of
bad partners, of size at most k−1. Keep a subset R(y) of S(y) in
decreasing order, and an explicit set J(y) of labels cheaper than y,
such that

* y is spanned by J(y) ∪ R(y),
* R(y) is inclusion-minimal for this property with J(y) fixed.

Initially take J(y) = N(y) outside S(y) and R(y) = S(y).
Minimality follows from the fundamental circuit. When R(y) becomes
empty, y loses. The sets J may include earlier challengers whether
or not they themselves survive. Every certificate refers to the
original ground set.

**Shortening rule.** Suppose R(x) and R(y) have the same nonempty
initial segment A, x < y, and every member of R(x) outside A is
cheaper than y. Pick a in A. By minimality and closure exchange,

    a is spanned by {x} ∪ J(x) ∪ (R(x) outside {a}).

Consequently delete a from R(y), adding x, J(x) and R(x) outside A
to J(y). These additions are all cheaper than y, and A outside {a}
is still available. Minimise the new R(y) by free rank tests.
This strictly reduces its length. The witness x only needs to satisfy
its invariant at the time the rule is applied.

## 3. Sorting out prefixes

Process lengths d from k−1 down to 1, always sending shortened lists
to their new, smaller length. At a fixed d, process proper nonempty
prefix lengths j = 1,…,d−1 in increasing order.

For a common prefix A of length j call the next partner c. Across
all current challengers in this row A let u_A be the cheapest next
partner, and choose x attaining it. Since x < u_A, shorten every y
in the row with y > u_A by Section 2. The entire suffix of x is at
most u_A. The remaining challengers in the row satisfy

    y < u_A ≤ c < every member of A.                            (2)

Keep this u_A fixed throughout the current prefix step. This takes
linear comparisons across the rows.

Inductively each distinct surviving j-prefix has an assigned member
of its prefix, with at most L_j prefixes assigned to any one basis
label. Start with L₁=1. Construct a simple bipartite graph with rows
A, columns c and one edge per distinct (j+1)-prefix (A,c). Its row
label is the assigned member of A and its column label is c.
An edge can stand for many challengers. Choose a representative y_e
whose **original** b(y_e) is cheapest among them. This takes linear
comparisons across all groups.

Choose a large constant H depending only on k,L_j as in Section 4.
Peel vertices of degree less than H, taking their remaining edges
out of this graph and assigning each such prefix to the label of
the vertex that removed it. Their challengers survive for the next
prefix step. Thus any one basis label receives at most

    L_{j+1} = H(L_j+1)

prefixes, counting its possible roles on both sides. If a nonempty
core remains, Section 4 packs paths and Section 5 targets all
challengers on one edge of each path. Delete just those target edges,
then resume peeling and packing. Every edge eventually receives an
assignment or is targeted. Assignments restrict to any surviving
subfamily.

After the last prefix step there are at most L_d r distinct complete
lists. For each keep a cheapest challenger and **shorten** every other
one by the rule with A the entire list. These others may still win.
The total additional number kept is at most C_k r for
C_k = Σ_{d=1}^{k−1} L_d. For d=1 no graph step is necessary.

## 4. Packing paths with a common cut

Write ℓ=k−1, L=L_j, B=kL+1, T=kB, C=3^k and H=8CT.
Let m be the number of edges in a nonempty core of minimum degree H.
Colour basis labels red, blue or white. Keep an edge for this round
if its row label is red, its column label blue and every other member
of S(y_e) white. These constraints involve at most k−1 distinct keys,
so some colouring keeps at least m/C edges by averaging. Find it
by free search. This colouring only needs to serve the representatives.

At each vertex split its eligible incidences in fixed public order
into chunks of size at most H, making one vertex copy per nonempty
chunk. Both endpoints are split independently. There are at most
4m/H copies in total, since there were at most 2m/H original vertices
and at most 2m eligible incidences. Each copy inherits the original
label and row start u_A or column end c.

Find a maximal edge-disjoint packing of paths of ℓ edges in this
split graph satisfying

* all k original basis labels along a path are distinct,
* some common cut lies in every closed interval [u_A,c] of that path.

For fixed k,H this takes O_k(m) comparisons. Enumerate all walks of
that length from each edge in the bounded-degree graph, check distinct
labels structurally and compare the largest start with the smallest
end. Greedily accept paths using only unused edges.

**Packing bound.** In the graph of unused eligible edges, prune
simultaneously at each row copy the B largest ends and at each
column copy the B smallest starts, or all available edges if fewer.
Repeat for k rounds. A survivor would give another path. Start with
that edge and any cut in its interval. Extend at alternating ends
of successive edges, stepping back one pruning round each time.
At a row the previous round supplied B choices with at least as
large an end and the same start. At a column it supplied B choices
with at most as large a start and the same end. Every choice still
contains the cut. At most k labels have been used. Each forbids at
most one choice at a row by simplicity, or at most L choices at a
column by the prefix assignment. Thus B suffices for a fresh label.
Only ℓ−1 extensions are needed. This contradicts maximality.

So at most T times the number of copies remain unused, at most
m/(2C). There are at least m/(2Cℓ) paths. Removing one edge per
path gives geometric shrinkage of the core. All rounds at one
prefix length therefore cost O_k(n) comparisons in total.

## 5. Turning one path into a price

For each path select the edge e whose representative has the
**largest** b(y_e) on the path. Target all challengers on this
edge, assigning them the common interval

    [1 + max pos(y) over challengers on e, pos(b(y_e))].

Each of those challengers is earlier than every path vertex by (2)
and the common cut. Indeed all column labels are at least the cut
and each row label exceeds an adjacent column. Each representative
on the path is likewise earlier than every vertex. The upper endpoint
is at most the position of every target's own maximum, by the
minimum choice within e. It is at least the position of **every**
support member of every representative on this path, by the maximum
choice across edges.

Project onto the k vertex labels and ℓ representatives by contracting
the rest of F and deleting all other outsiders. Each representative
now has precisely its two adjacent vertices as fundamental support.
Any further path vertex in its support would be a bad partner, and
the colouring forbids that. The ℓ representatives together with the
two endpoint basis labels form a circuit of size k+1. This set is
dependent by rank. At each vertex its fundamental cocircuit meets
the set in the two consecutive elements of the sequence

    first endpoint, first representative, …, last representative, last endpoint.

A circuit contained in the set cannot meet any of those pairs
exactly once, so it must be the whole set.

## 6. A single interval code across all paths

Use all selected paths together from every round, prefix length
and list size. Draw an arc i → j for distinct paths if a basis
vertex of i belongs to the original support of some representative
on j. The lower endpoint at i is at most that vertex's position,
which is at most the upper endpoint at j. Shared vertices force
arcs. Reusing a representative also forces an arc via its adjacent
vertices. In an independent family the projections of Section 5
therefore coexist with no cross incidences. Their ranks add, since
the retained basis vertices are independent and span the respective
blocks. Restricting to their circuits gives a direct sum. Thus no
independent family has size t.

The [interval coding lemma](../prices/CIRCUIT_PRICES.md#1-intervals-with-weak-precedence-constraints)
now gives a simultaneous point in every interval with O(n+n log₂(2t))
bits given the graph. There are at most n paths because each targets
a new challenger. The graph itself is available by transcript replay
from Section 1. This completes the price menu. The procedure does
not compare any unknown input against a numerical forecast.

## 7. Complete recursion

Take D ≥ max(65536k,32(2+C_k)). In the low-rank circuit case of
Section 1 the two general children have combined size at most

    n/8+r + r+5n/32+C_k r ≤ n/3.

For general calls orient so the working matroid excludes t rank-one
classes of k+1 in direct sum. At rank ≤ n/D apply the
[parallel-class low-rank step](STAR_FILTER.md#1-a-one-sided-low-rank-step).
Otherwise use [nomination and restoration](STAR_FILTER.md#2-get-many-distinct-nominations-at-low-suspension-cost)
with A=D+1 and η=1/(16 D A^(k+1)). These constants allow rank
r ≥ n/D. For suspensions hᵢ and distinct nominees wᵢ, i=0,…,k,

    h₀ ≤ ηn,    hᵢ₊₁ ≤ hᵢ+wᵢ,    wₖ ≥ r−h₀.

For z=max(0,maxᵢ(wᵢ−D hᵢ)), iteration gives wₖ ≤ A^k(D h₀+z).
Thus z ≥ n/(2 D A^k). At a maximising round the restoration call
in the reversed dual has size w+h and rank h with D h ≤ w, hence
is a low-rank circuit call. This is where one-sided exclusion
matters. Its w certified winners leave a general call of size n−w.

Charge general calls at full size and low-rank calls at half size.
Dense children weigh at most n−w/4, and low-rank parents pass on
at most two thirds of their weight. The total charge is O_k(n),
proving the theorem. This bound permits very large constants even
before accounting for free structural search.

## Proof status

[PathFilter.lean](../../LinearMatroid/PathFilter.lean) checks the
closure exchange and substitution, common-cut path extension given
the pruning choices, packing arithmetic, child size and dense-round
estimates. The theorem `pathCircuit` proves the full path set and
every single deletion have rank k given the adjacent hyperplane
witnesses and rank cap. The counting of pruning choices, construction
of the projected hyperplanes,
coding and end-to-end algorithm remain written arguments.
The theorem does not provide a uniform constant as k,t grow.
