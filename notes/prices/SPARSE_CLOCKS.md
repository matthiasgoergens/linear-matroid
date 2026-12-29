# Only the order on the triggers needs a forecast

Let A(a) be the worst exact Las Vegas comparison rate per label
through size a, and l = max(1,⌈A(a)⌉). Use a ≥ 1, a strict order
with public tie breaks and free structural computation.

**Exact theorem.** Give a hidden menu of families of orders with
public positive weights summing to one. For each family and each
set T of s ≤ n/(a+1) labels **independent in both the matroid and
its dual**, require at most 2^(as) possible relative orders on T.
On any input belonging to a family of mass at least 2^(−h) we
can find the exact minimum basis in expected

    O(l n + h) comparisons.                                    (1)

The algorithm knows neither h nor the correct family. It is always
correct, including off promise. Even a family with many more than
2^n members is allowed. The same proof accepts 2^O(as) with an
adjustment of constants.

Examples for one family include a separate public list of up to
2^a possible absolute ranks for each label, or a shuffle of up to
2^a ordered lists. For the latter, send each successive label's list
index in the induced shuffle. Thus the exact comparison rate for
hidden shuffles of w lists costs O(1+A(max(1,⌈log₂ w⌉))) plus the
menu cost per label. Compare [chain tiers](CHAIN_TIERS.md).
Taking w=n just recovers a constant-factor reduction from n to
log n, insufficient for linearity.

**Partial theorem.** In one call on m labels allow 2^O(m) public
tables. Each table gives each label a list of up to 2^a possible
prices from 0 through m. Write G for the true minimum basis and
r(x) for the position starting at one. Draw x → y for each exchange
from x in G to y outside G. A winning row x is hit if its list
contains a p satisfying

    r(x) ≤ p,       p < r(y) on every outgoing arrow.           (2)

Count the hits in the best single table in hindsight, writing X
for those rows. For b ≥ 1 we can report q winner guesses with e
mistakes using O(m(b+l)) expected comparisons, with

    q ≥ |X| − m/b,       e ≤ m/b.                               (3)

The list on a missed row may be entirely wrong. No condition is
placed on losers. The table can encode G itself. The guesses may
be different labels from the hits. The reversed dual gives the
same result for losers. Already certified arrows may be ignored
when checking (2), by erasing them in the graph below.

## Insert one winning row at a time

Use [whole-cell closing](../general/CELL_CLOSING.md) with a new
choice of arrivals. Keep only X on the winning side and all outsiders.
Choose a valid p(x) for each x in X. Insert the winners in order of
increasing p, breaking ties by ID. Insert each outsider at the step
of its **last** remaining neighbour. Isolated outsiders are separate
singletons. At each step all fresh vertices form one star centred at
the new winner, possibly a singleton. Close and remove the component
containing that winner if its size exceeds a. All other components
were already small. The new winner has no previously arrived neighbour.
In particular every closure includes a fresh outsider.

Use the fresh star as one piece and the components of the old part
of the closed block as separate pieces. Use the remaining terminal
components as pieces. The old and terminal pieces have size at most
a. A fresh star projects to rank one, regardless of size, so its
optimum costs at most its size in comparisons.

Call the new winner z at closure the trigger. Give **every** winner
in its block price p(z). For every arrow x → y between pieces the
source was closed, and y arrived at or after this closure. Indeed
if y arrived earlier it would have joined x before either was removed.
If y arrived at closure it was part of the fresh star. Write w for
the winner at whose step y arrived. Then

    r(x) ≤ p(x) ≤ p(z) ≤ p(w) < r(y).

Give each outsider the largest incoming crossing price or zero.
Thus we have the [price inequalities](PRICE_CHAIN.md) on all
interpiece arrows with no need to distinguish ties numerically.

Send G, X, the fresh mask for closed blocks and the set of triggers.
Send spanning tree degrees inside each closed or terminal block in
unary. Crossing arrows go strictly forward between blocks, so the
[forest decoder](../general/SEAL.md#2-send-the-partition-in-linear-bits)
recovers the blocks without knowing their order. Each closed block
has its single marked trigger. Its price needs just a bits using
**that label's own list**, in public block order. The blocks are
disjoint and each closed block has at least a+1 vertices. Thus all
the price indices together cost at most m bits. No record of the
order of the other winners is required.

The resulting price menu has 2^O(m) entries including the table
choice. Apply [price search](PRICE_CHAIN.md#3-probe-the-final-chain-once)
to certify the crossing arrows outside m/b exceptions. Use the
[public nomination search](../general/CELL_CLOSING.md#2-find-a-public-family-of-disjoint-small-or-easy-problems)
with pieces of size at most a or rank at most one. At the true
witness omit exceptional rows and suspend exceptional outsiders.
This retains at least |X|−m/b rows. Solve the public disjoint
projections and nominate their winners, proving (3).

## A local constraint throughout a hard refinement

At any [clean transcript](../pivots/SHARED_EXCEPTIONS.md#simultaneous-cleanup-under-a-hard-law)
take **any one** remaining part of m labels. Condition on this
transcript. Even after P further expected comparisons and then
choosing the menu, (3) and the stopping inequality give

    E |X| ≤ O((P + m(b+l))/R + m/b).                           (4)

Indeed q ≤ 13 times expected comparison cost divided by R plus
48 times expected errors, in expectation. The original variance
term can be discarded. The answers and positions here are local.
With b = ⌈√R⌉, P = o(mR) and A(a) = o(R), this is o(m).
In particular a may be a tower of height ⌊√R⌋ for large R by the
[general comparison bound](../general/FUTURE_TREES.md).

For example even **given the actual local basis as free advice for
designing the lists** and any further O(m) bits about the order,
the expected number of labels whose true ranks are in their own
lists is o(m). Enumerate the advice possibilities as tables and
apply both polarities. The result also holds for ranks within a
subset selected by that advice. Include its set of global positions
as m extra advice bits to translate local ranks. No membership
oracle is supplied to the comparison algorithm.

## From sparse order projections to exact optimisation

Use only ordinary minors in [four-corner repair](../repair/SQUARE_REPAIR.md)
with sample rates 1/4. At a call on m labels take X=G and p(x)=r(x)
in the witness. Use the full graph. The trigger set T is independent
as a subset of the basis. It is also coindependent. Each trigger
has a fresh outsider whose fundamental circuit contains the trigger
and no later trigger. Therefore the complement of T spans the
triggers in order, by induction. Independence and coindependence
lift through minors. Thus T qualifies for the original family's
projection bound, with s ≤ m/(a+1).

In place of the list indices, send the relative order on T by the
family's projection code in at most as ≤ m bits. Send the set of
their **current** ranks as an m-bit mask. Sorting these numbers and
pairing them with the decoded order gives the required prices.
This avoids any requirement on the absolute ranks after taking a
minor. The mask and forest code above, including this replacement,
fit in 12m bits per family (four masks, unary degrees of sum below
2m with m terminators, projection and rank mask, with padding).

Keep one population of family weights across the whole repair.
At each call run both phases of price search with parameter
B = 4096 l. Distribute each family's current mass over its padded
words and the auxiliary chain records. At the end of each phase
sum back to families and renormalise. Invalid words may use dummy
prices. In phase one give the ordered binary tree shapes equal
conditional weights. The actual insertion history has a witnessing
shape of cost at most 2m+1 bits. In phase two guess the final chain
ranks with m bits. As in [price search](PRICE_CHAIN.md), mass at
most doubles per insertion trial (one per label) or forecast row
(two per label), and each exception boosts the true record by at
least 2^B. In phase two one can keep the original mass and add
2^B copies to surviving unresolved records. If a family would lose
all records in phase one, include the tree witnessing actual ranks,
which exists independently of its prices by reverse insertion.

Thus the log mass of the true family grows by at least B u − 32m,
where u counts the two phases' exceptions with multiplicity.
Indeed two 12m words, 2m+1 shape bits, m chain bits and 3m growth
bits fit that allowance. Only auxiliary records are restarted.

Search publicly for any basis and partition into pieces of size
at most a or projected rank at most one, minimising the cover of
uncertified crossing exchanges. The true construction witnesses
a cover of size at most u. Solve the selected projections exactly
for at most l m expected comparisons. By [forcing the cover](../pivots/GRID_DEFICIT.md#why-arbitrary-public-pieces-work)
the union has at most 3u erroneous membership bits. The partition
and prices need no verification beyond the public crossing test.

For any finite depth truncation, supply exact answers at the
frontier without changing weights. Write V,U for expected total
charged volume and exceptions. The family's log mass starts at
least −h and ends at most zero. The four-corner child bound for
k wrong membership bits is m/2 + 6k, conditional on the current
prediction. Thus

    4096 l U ≤ h + 32 V,       V ≤ n + V/2 + 18 U.

Since l ≥ 1 these imply l V ≤ 3 l n + h. The local price probes,
projection solves and filters cost O(l V). Execution is sequential
and uses fresh corner samples after each prediction. A deeper truncation could change the population
seen by a later sibling, so we only couple runs up to the first
frontier. For a formal termination argument run
with a global cap of n² total entered labels, then sort the original
input on overflow. One can analyse a fixed depth n²+1 truncation
without this cap. Excess volume at that depth implies the cap
was reached earlier. The capped run and truncation agree up to
overflow since reaching that depth already exhausts the cap.
Markov gives expected fallback cost O(l n+h). This proves (1).

The general question is still open. Arbitrary relative orders on
s trigger labels can require log₂(s!) bits, and a linear-size price
menu alone need not be available at constant a.

[Lean](../../LinearMatroid/SparseClocks.lean) checks the common
price inequality, the induction for coindependence, index budget,
stopping bound and scaled volume arithmetic. The construction and
composition of comparison algorithms are written proofs. Run
`python3 -B scripts/check_local_prices.py` for exhaustive checks
of the graph step through five vertices, omitting isolated rows
whose inclusion has no effect on the crossings.
