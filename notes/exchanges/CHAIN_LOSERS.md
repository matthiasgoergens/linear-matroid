# A sorted chain pays only for actual competitors

[Local rows](LOCAL_ROWS.md) remove the global chain requirement. Each competitor can use its own sorted lists of targets.

Let C be a chain in the known partial order P. Minimise in any
matroid, with strict priorities after public tie breaking. Write W
for the union of all [possible exchange](SWAP_COMPONENTS.md)
neighbourhoods of chain members, m = |W|. Structural work is free.

**Theorem.** For any positive integer b, at most bm deterministic
comparisons certify every chain membership except for a known set of
size at most ⌊2m/b⌋. Every comparison can be a possible exchange
incident to C under the initial P.

There is no charge for other labels, even for arbitrarily many
[bridges](CHAIN_BRIDGES.md) whose relative positions would have to
vary to preserve all the relevant comparisons. Even on a single
chain with no other structure this saves a third of the probes
in the [earlier bound](../entropy/CHAIN_SANDWICH.md).

For example take a chain d < e, parallel pairs (d,v) and (e,u),
and u < f < v for each of arbitrarily many extra labels f in a
separate summand. Each f is a bridge. Only u,v can compete with
the chain. This small example just illustrates the difference in
the bills.

## Why one bit per competitor suffices

Imagine guessing a subset L of W that must lose. Consider all
P-extensions in which every member of L loses. Skip empty families.
There is a **single** extension q in this family putting as many
labels as possible before each chain member simultaneously, in
the sense of set inclusion.

To see this, take two family members s,r and a chain label c. Keep
the strict s prefix of c, insert all still missing members of the
strict r prefix of c in r order, then finish in s order, skipping
duplicates. Every inserted label retains all its r predecessors.
Every other label retains all its s predecessors. This proves both
legality and preservation of the required losses by monotonicity
of span. No chain label was inserted, since the two orders agree
on the chain. Thus no chain prefix shrank. Repeat for each attainable
pair x before c, using a witness order for that pair as r.

Fix one such q for each L, **before any probes**. On the sorted row
of chain neighbours of x in W forecast the last neighbour preceding
x in q, or zero for none. This is a menu of at most 2^m records,
each giving one position per row. The menu makes no reference to
the eventual probe answers.

## Probing and charging

Apply the [weighted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma)
with b probes per row. For completeness, start all records at weight
one. In a row, repeatedly probe a weighted median of the positive
forecasts whose comparison is still undetermined in that row. Each
probe leaves at most half this weight unresolved. If any survive b
probes, multiply their weights by 1 + 2^b. Total weight at most doubles
per row. Thus for **each** record the number h of unresolved rows
satisfies bh ≤ 2m.

In the resulting partial order choose p putting outsiders as early
as possible and t putting them as late as possible relative to C.
These simultaneous extremes exist by the prefix argument with no
loss requirements and its order reversal. The greedy winners in C
under p are contained in those of every consistent order, which in
turn are contained in the winners under t. Enumerate the two answers
for free. Their chain difference S is exactly the uncertainty set.

Now use the record L of competitors losing in t. Its q can disagree
with probes. Two things nevertheless hold.

* Every chain winner of t wins in q. Otherwise [direct exchange](DIRECT_EXCHANGE.md)
  supplies a neighbour winning in q and losing in t, forbidden by L.
* Every label preceding a chain member in t also precedes it in q,
  by prefix maximality in the original family.

By the [exchange matching](EXCHANGE_COVER.md) from p to q, each
y in S is matched to a distinct competitor x with x before y in p
and y before x in q. The forecast z for x is therefore y or later
in the chain. It precedes x in q and hence in t. Thus p puts x
before z and t puts it after z. Both orders agree with every probe,
so this row is unresolved for the chosen record. Consequently
|S| ≤ h ≤ 2m/b. No actual guess of L is required.

## Combining chains

For chains covering t distinct labels with total neighbourhood size
D, use bD probes and leave at most n − t + 2D/b labels. Use the
initial order for each chain, contract certified winners and delete
certified losers. In particular, exposing chains covering a constant
fraction with D = O(n) in linear expected comparisons on each
recursive instance would give linear expected comparisons overall.
We have no universal construction. A single very dense neighbourhood
can be cheap here if its members all compete with the same chain.
The difficult case is repeated charges across different chains.

## Verification

[ChainLosers.lean](../../LinearMatroid/ChainLosers.lean) constructs
the splice, proves simultaneous prefix maximality for any finite
list of pairs, charges the difference to distinct unresolved rows
using direct exchange and matching, and checks the numerical bound
from a [row trace](../../LinearMatroid/ChainProbe.lean). The menu
construction, interpreting the last neighbour as the row forecast,
and assembling the comparison algorithm are written arguments.
