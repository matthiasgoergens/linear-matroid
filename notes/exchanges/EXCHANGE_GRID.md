# Why a missed winner may need a partner that still wins

[Direct exchanges](DIRECT_EXCHANGE.md) show that every changed
winner has an oppositely changed neighbour. Membership bits on
any exchange cover determine the entire optimal basis.

[One matching covers every mistaken label](EXCHANGE_SATURATION.md)
using reversed possible exchanges. Two maxima per outsider bound the
mistakes on a specified subset of the predicted basis.

[Exchange cover](EXCHANGE_COVER.md) matches every missed winner to
a distinct predicted winner by a possible exchange. Can we require
each partner to be a **wrong** prediction as well?

No. With d misses, even a maximum matching between the two sets of
disagreements can have size only about 2√d. This happens over every
field. The square root is sharp for the three chains below.

## A simple graph on five vertices

Read 12 as the undirected edge joining vertices 1 and 2. The known
comparisons are the three chains

    X = 12 23 02
    B = 01 34
    Y = 24 03 13

in increasing cost, with nothing known between chains. Compare the
orders X B Y and Y B X. Kruskal takes the entire first chain and 34
in both cases. All three winners from X must be replaced by Y.

Here is the complete list of [possible exchanges](SWAP_COMPONENTS.md)
between X and Y, grouped by the number of B edges already processed.

    0    (23,13)  (02,03)
    1    (23,03)
    2    (12,03)  (23,24)

To check a pair, contract that B prefix and the strict prefixes of
the two edges in their own chains. The edges must become parallel
nonloops. These exhaust the legal prefixes at which both are available.
In particular **12 and 02 have just one neighbour between them**, 03.
Only two pairs can be matched. Even permitting pairs on the same side
cannot help as each side is a known chain.

This also explains why we cannot simply strengthen the
[ideal matching theorem](../cuts/IDEAL_MATCHING.md) by replacing incomparable
pairs with possible exchanges. The obstruction already concerns the
support of the matching, before imposing any cut inequalities.

## The sharp three-chain bound

Let X and Y each have d labels and let B have m. The transcript is the
disjoint union of these three chains. Suppose X B Y selects X and some
subset of B, and Y B X selects Y and **the same** subset of B.
If a rows in X and b columns in Y together meet every possible
exchange between X and Y, then

    d ≤ a + b + ab.

Call the chosen rows and columns hubs. By König's theorem a maximum
matching of size k gives a cover of size k, so d ≤ k + floor(k²/4).

**A moving matching.** Contract the first t labels of B. For each
row x, start with its strict X prefix and add Y in order. Put a dot
at the column where x stops increasing rank, if it started live
and ever stops. By the symmetric rank square test these dots form a
matching, and their union over t is exactly the graph in question.

For a fixed row, the number of Y prefix lengths for which it raises
rank decreases weakly with t. It starts somewhere in [0,d+1].
A value j in [1,d] means a dot in column j, numbering from one.
Thus the times a row carries any dot form an interval, as do the
times of any particular dot. The same applies to columns.

Write R(S) for the original rank of S together with the first t
labels of B. Let D count dots and U count rows no longer raising
rank after all of Y, including rows already dead at the empty prefix.
Summing marginal ranks gives

    D = R(X) + R(Y) − R(∅) − R(X∪Y),
    U = d + R(Y) − R(X∪Y).

Initially U = D since X is independent. Finally U = d since Y B
spans everything. On adding one B label, the increments at ∅, X, Y,
X∪Y are e,s,s,f with 1 ≥ e ≥ s ≥ f ≥ 0. Equality of the two middle
increments is exactly the shared decision on that label. Hence

    ΔU = s − f,     ΔD = 2s − e − f.

Whenever U increases, s = e = 1 and f = 0, so D increases too.
It suffices to count the initial dots plus all positive changes in D.

At every time D equals the number of hubs carrying dots minus the
number of dots joining two hubs. Each hub can start carrying dots
only once, counting time zero. Each hub pair can stop carrying its
dot only once. This pays at most a+b+ab in total.

## An extremal construction over any field

Take positive a,b and d = a+b+ab. Put a hubs on the row chain with
exactly b ordinary rows in each of the a+1 gaps, including both ends.
Dually put b hubs on the column chain with a ordinary columns per gap.
Use the following initial coordinate vectors.

* Pair each row hub with a distinct ordinary column after the last
  column hub. Pair each column hub with a distinct ordinary row after
  the last row hub.
* Give each pair one shared unit vector and each remaining label its
  own new unit vector. These coordinates span dimension 2d−a−b.

We specify B by appending two vectors per hub pair, contracting them
as we go. Use representatives for each chain that preserve the span
of **every prefix** modulo the contracted vectors. Ignore a zero
representative. The other representatives are independent coordinates
except for explicit pairs sharing one coordinate. Consequently the
dots are exactly those pairs. A vector specified in a quotient can
be lifted by the same expression in the current representatives.

Visit row hubs in decreasing order, and within each row visit column
hubs in decreasing order. At row hub i and column hub j, their current
coordinates u,v are paired respectively with a later ordinary column
and a later ordinary row.

1. **Merge.** Append u−v. After contraction the hubs share a coordinate.
   The two later copies now duplicate earlier labels of their own
   chain, so replace them by zero. One dot joins the hubs.
2. **Split.** Let s be the unused row coordinate in the gap immediately
   before i reserved for j, and t the analogous column coordinate
   before j reserved for i. Append u−s−t. After contraction replace
   the row hub by u−s = t and the column hub by v−t = s. These changes
   subtract earlier vectors in each chain. Two dots now run from
   hubs to ordinary labels.

The fresh coordinates are independent of everything else still in use.
After the split, s and t replace the three coordinates u,s,t with
one relation, so the coordinate description persists. On the next
visit to either hub the opposite index has decreased. The partner
left in the intervening gap is therefore later than the new opposite
hub, as required for the next merge.

Each merge leaves the rank of either full outer chain together with
the B prefix unchanged, since both u and v already appear in each
chain. Each split raises both ranks by one, since one fresh coordinate
lies outside each chain's span. Thus the B decisions agree. After ab
splits each side spans dimension d+ab = 2d−a−b, the whole space.
The two orders have exactly the advertised answers.

Every dot touches a hub. The initial dots already form a matching
of size a+b. Hence equality holds, and taking a=b=h gives 2h matched
pairs for h²+2h misses on 4h²+4h labels.

## Verification and scope

[Lean](../../LinearMatroid/ExchangeGrid.lean) proves the corner arithmetic
and the bound from interval tracks, the cover identity and the
blocked-row recurrence. The derivation from matroid rank and the
vector construction are written proofs. The [checker](../../scripts/check_exchange_grid.py)
computes the graph from prefix spans over the binary field for all
1 ≤ a,b ≤ 6 and checks the five-vertex example using path coordinates
on the tree 0–1–2–3–4 with bits 4,1,2,8 respectively.

This is a limitation on charging errors to pairs of changed labels.
It gives no superlinear comparison lower bound. Three sorted chains
can of course be merged in linear time.
