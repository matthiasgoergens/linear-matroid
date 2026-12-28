# Learning shared suspects without forecasting them

Suppose every team has a few local suspects, while a large pool of
outsiders can affect any team. We want to choose the local hierarchies
after seeing comparisons. Forecasting the common pool separately for
each team can make the [adaptive guarantee](ADAPTIVE_CHARGES.md)
vacuous. A single [grouped scan](GROUPED_PIVOT.md) removes that term.
Its cost depends on how many shared slots the benchmark actually uses
and how many rows it leaves out.

## Benchmark

Use the [tree of charges](TREE_CHARGES.md) setup. There are m rows
in the guessed basis H and n ground labels. Freeze a public hierarchy
on H ending in regions, each containing one or more rows. One region
containing everyone is allowed.

* For each outsider take its maximal eligible public nodes. These
  shared slots are fixed **before** any rows are discarded. Assign
  each possible hit under such a slot to that slot.
* The remaining pairs are local. In each region use the adaptive
  type and forecast rules on just the local lists. Rows of the same
  type must still have identical eligibility within the region for
  local purchases. Singleton types suffice.

A benchmark retains W, buys c shared slots covering its shared hits
and b local slots covering its local hits. It can choose any local
tree on the retained rows of each region. Let E be the sum of local
forecast errors at the dearest retained rows of represented types,
as in the adaptive theorem. All these benchmark choices may depend
on the true order.

**Guarantee.** For fixed positive integers k,D,L and fixed positive
rational j, expected O(n) weight comparisons suffice to return a
set S with a certified upper bound s on its mistakes, satisfying

    E_random[|S| − k s] ≥ |W| − k(b+c) − E/L − m/D
                            − j c − (k/j)(m−|W|).

This holds against every benchmark. The algorithm only sees the
public data and comparisons. It may use exponential uncharged work.
The certificate holds on every run.

## Scan first, optimise locally second

Form the bipartite graph of rows versus shared slots. An edge is
active exactly when the corresponding hit occurs. Write j = d/a.
Make a twins per row and d per slot, with complete bipartite edges
between corresponding families. Put each row twin in its own group.
For each outsider and twin index group together that copy of all
its slots. A row twin meets at most one vertex per such group.

Run one uniform grouped pivot scan. Twins are either all victims or
all kept. Indeed the first kept neighbour kills every twin if none
has yet been kept, and the first kept twin kills every live neighbour.
Discard the victim rows R and buy the victim slots B. This covers
all shared hits of the remaining rows. The grouped scan costs expected
O((a+d)n) comparisons even if there are quadratically many slots.

Now run the adaptive algorithm independently inside each surviving
region with fresh coins. Restrict the types, retaining their original
local candidate lists and forecasts. Buy its local slots and attach
its trees below the public hierarchy. The [tree theorem](TREE_CHARGES.md)
bounds mistakes by the sum of the two bills. Empty nodes may be
ignored. Return the empty answer instead if the score is negative.

## Proof of the score

Fix the benchmark before the scan. In the expanded graph put on each
active edge the probability that its row twin takes its slot twin
as a victim. Swapping their two groups proves this is also the
reverse probability. Thus the mass at each vertex is its victim
probability. Summing on the two sides gives

    d E_random |B| = a E_random |R|.

All mass incident to twins of W goes to the dc twins of its purchased
shared slots. Hence E_random |R ∩ W| ≤ jc. In particular

    E_random [|R ∩ W| + k |B|]
       ≤ (1 + k/j) E_random |R ∩ W| + (k/j)(m−|W|)
       ≤ (j+k)c + (k/j)(m−|W|).

There is a subtlety in applying the local theorem. Removing R can
make a type's dearest retained row cheaper and its forecast much
worse. Use the **old** representative throughout the rounding proof.
For a type with m' survivors, drop it if either original error count
exceeds Lm'. This still costs at most the original error divided by L.
Otherwise round the count in W outside R down on the new grid.
The new cutoff is no dearer than the old representative. The
[forecast sandwich](ADAPTIVE_CHARGES.md#why-rounding-does-not-amplify-forecast-error)
therefore puts its reported list inside the old hit list, even if
the old representative itself was discarded. Pull back the old
local tree to these prefixes. This costs at most b local slots and
loses at most E/L + m/D further rows. Combining the bounds proves
the claim.

## When this helps

With c shared slots and h omitted rows the extra scan penalty is
jc + kh/j, minimised at 2√(kch) for positive c,h if one can tune j
freely. The linear bound above assumes fixed a,d. We can take the
best certified result over any constant menu of such ratios.

For example, take r coordinate vectors as the guessed basis and
add c dense columns with all entries nonzero and r−c parallel copies
of distinct coordinates. Choose the dense columns to be independent
on the remaining c coordinates, for example by a Vandermonde matrix
over the rationals. The outsiders are another basis. Start with an
empty transcript and put all dense columns first in the true order,
then the coordinates, then their copies. With fundamental exchange
eligibility each dense outsider hits every row. The parallel copies
give r−c distinct row types but no hits. Empty forecasts for all
pairs cost at least (r−c)c at W = H. With one public region we have
E = b = 0 and the scan pays for just c shared slots in the benchmark.
For c = floor(r/(100k)) the old error term is quadratic and the new
score is linear for j = 1 and D = 4. A fixed tree also works here.
The example isolates the saving in forecast charges.

For the general problem we still need to find public regions and
local forecasts that admit a positive linear guarantee. In particular,
an outsider eligible only after discarding a few exceptional rows
can be cheap in a fully adaptive tree and expensive here.

[Lean](../../LinearMatroid/HybridCharges.lean) checks the tree assembly
with exactly b+c slots and the payment inequality after clearing
denominators. The scan analysis, rounding argument and comparison
bound above are written proofs.
