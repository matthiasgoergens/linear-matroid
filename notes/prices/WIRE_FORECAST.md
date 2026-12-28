# Saving a rejected rank on a wire

[Group forecasts](GROUP_FORECAST.md) treated two layers of groups
between the labels. The same conclusion holds for **any bounded
number of layers**, even if the graph of directions has quadratically
many edges and we never name the contacts that matter. At arbitrary
depth the wire term has a logarithmic dependence on path length.

Use a directed network with source and target labels. Whenever a
source reaches a target the source must be cheaper. We need only
one path per direction to be covered, chosen publicly given the
network. Other reachable pairs may be omitted. Write e for the
number of wires and d ≥ 0 for an integer such that the chosen
paths have at most 2^d wires. Hidden network descriptions may
include roles. The routes can just be canonical shortest paths.

**Preparation theorem.** For a public menu of at most 2^C such
networks, K ≥ 1 integral and 0 < ε ≤ 1, spend

    O((n log₂(K+2) + C + (1+d)e)/ε)

deterministic comparisons, with free structural work. Process
labels in any fixed order. The result is a certified chain with
brackets for the omitted labels. For each menu entry giving true
directions we can exclude at most εn labels, depending on the entry.
Every remaining covered direction is certified or both endpoints
are omitted and the later bracket is strictly inside the earlier
one, containing fewer than 1/K as many actual ranks. Later refers
to processing time. As in [the original theorem](FORECAST_CHAIN.md)
the algorithm need not identify the exceptional labels.

This does not assume a linear circuit representation of a matroid.
Reachability has to give true inequalities, so a circuit with
cancelling paths need not work. Conversely no algebra is required.

## The online problem

Give each vertex a hidden integer price nondecreasing along every
wire. For our application sources and targets have their actual
ranks. Internal vertices can take the largest rank of a source
reaching them, with default zero. This assignment works even if
the network is very far from a tree.

At a request for target t we need to name a number in a hidden
interval [l,u] containing its price. We have a public menu of
offers. Each gives a number z and a path from a source s to t.
Require

* Every offer has price(s) ≤ z.
* Some offer has l ≤ price(s) and z ≤ u.

The second offer is the witness. Neither its identity nor the
interval is public. Menus may change completely between requests,
and can depend on all previous answers. For r requests the
encoder can guide the decoder using at most

    2r + (1+d)e bits.

## Save the rejected number

Keep a ledger of cut wires, each carrying one saved number.
A wire a → b carrying z satisfies

    price(a) ≤ z < price(b).

Begin each request with the largest saved number on **any** path
in its menu, default zero. It is at most price(t). If it is at
least l, send a reuse bit and predict that number. Otherwise send
a fresh bit. Every witness path is intact, since any cut on it
would carry at least its source price and hence at least l.

Scan intact offers in increasing z with public tie breaks. The
minimum is at most u because a witness remains. If z ≥ l send
a stop bit and predict z. Otherwise

    price(s) ≤ z < l ≤ price(t).

Send a cut bit and the d-bit position of a wire on this path
where the price passes from at most z to strictly above z.
Cut that wire globally and save z on it. Continue the scan,
skipping offers with a cut on their path.

The new cut cannot damage a current witness since z < l. If
it damages a future witness, its saved value handles that request
at the very first test. This is why a single deletion is safe
even when different targets have unrelated lower bounds. Each
wire is charged at most once. Neither prices nor saved numbers
need to be sent. The decoder knows z before reading the cut.

One can also assign each wire a nonnegative integer length L
with Σ 2^(−L) ≤ 1 **on each chosen path**. Use a separate public
prefix code for each path. The wire term becomes Σ(1+L) over
wires, since only the current path's code is needed. For example
one long chain disjoint from a shallow network need not increase
the cost of any of the shallow wires.

## From requests to comparisons

Use the [grid](GROUP_FORECAST.md#what-the-earlier-report-supplies)
on each earlier omitted source's report. Classify its at most K+2
points by their position below or at least its own rank, using
⌈log₂(K+3)⌉ bits. Work in both time orientations, reversing the
network and reflecting ranks for earlier targets. Use separate
ledgers. An omitted mutual pair has both actual ranks inside both
reports. If the later report fails the required nesting, it
contains a grid point of the earlier one.

Mark each such later label once, specifying a low or high grid
witness. For low take the greatest low point from all earlier
linked sources. It is at least the witness and no greater than
the target rank. For high give one offer per earlier linked
source with a high point, using its **smallest** high point.
For the witnessing source this is still in the desired interval
since the interval contains the source rank. The online lemma
therefore supplies the prediction before learning the report.

The tape costs O(n log₂(K+2) + C + (1+d)e) bits, including two
mark bits per label and the insertion tree used to locate past
brackets in rank coordinates. The [causal preparation and two
final searches](FORECAST_CHAIN.md#from-messages-to-marks) now
apply unchanged. In particular actual rank counts are available
to a record through its insertion tree, not as comparison queries.

The same proof with [posterior reports](PRICE_CONTACTS.md) of
mass at most 2^(−m) bounds the expected number of later endpoints
of mutual nonnested contacts by O((n log₂(K+2) + C + (1+d)e)/m).
Here one pays for actual insertion ranks by the splitting code.
One may replace C by expected prefix description length given
the optimum, sending the optimum separately in n bits.

For an arbitrary matroid the true exchange graph is available
from the optimum alone. Its direct network can still have
quadratically many wires. We have neither a general cheap network
nor a bound on how many nested contacts remain. This preparation
does not improve the unconditional [optimisation bound](../general/FLOOD.md).

## Checks

[WireForecast.lean](../../LinearMatroid/WireForecast.lean) proves the
crossing and ledger invariants, the scan, uniqueness of its
decoded result and remaining tape, and the fixed-width budget
for arbitrary valid sequences. The grid reduction, variable
length variant and comparison algorithm composition are written
proofs. Run `python3 -B scripts/check_wire_forecast.py` to exercise the
encoder against a decoder that sees only offers and bits.

[Record caps](RECORD_CAPS.md) bypass the per-wire charge using
earlier reports on the same source's neighbours. The new cost
depends on local triangular patterns.

[Planar networks](SEPARATOR_WIRES.md) remove the path-length charge
for arbitrary planar direction networks via shortcuts and a different
wire order on each path. The variable-length ledger is checked in Lean.
