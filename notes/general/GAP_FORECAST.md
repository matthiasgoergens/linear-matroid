# Deterministic exact optimisation by forecasting the gaps left behind

[Splitting at flats](FLAT_SPLIT.md) charges the double logarithm to rank or corank, and to the number of queries for set minima on more keys than queries.

**Theorem (written proof).** On every n-label matroid, an exact
minimum basis can be found in deterministic worst-case

    O(n log₂(2 + log₂(n+1)))

weight comparisons. The same bound finds all maxima of n given
nonempty subsets of n keys. More generally, for greedy increments
of any known submodular function, add the description length of
the actual output under any supplied prefix code.

The [faster expected bound](FUTURE_TREES.md) for one matroid still
wins asymptotically if randomness is allowed. This result concerns
exact answers on every path, with no random repair. We assume strict
orders (break ties by ID) and free structural computation, including
enumeration of comparison trees, possible answers and forests.
There is no efficient RAM bound here.

## How to replace the random sample

The [one-forest solver](SPLIT_CODE.md) sorts a sample, then finds
positions among its members only until a component becomes small.
What does the sample actually have to do? Even a huge empty gap
is fine if the matroid splits into tiny components inside it.

Instead build a sorted chain by trying to insert every label once.
For analysis, inspect the **final** gaps. Take any large connected
component left in one gap. One number, the absolute rank of any
member, would have predicted the right insertion slot for **every**
member at its arrival. No chain element ever separated any two of
them. And we can describe which labels should share these numbers
without knowing the order inside the gaps.

The chain builder simultaneously penalises every short explanation
of why it failed. Hence the total size of those components is small.
We find them by the exact stopped search only after building the chain.

## 1. The graph visible from an answer

First consider a single call with m labels. For matroids the answer
is the greedy basis. Orient feasible exchanges from winners to
outsiders. Every arc goes forward in the actual order. Weak components
are the direct summands, computable without the answer. In an interval
contract the earlier labels and delete the later ones. The answer and
graph restrict to that interval. Earlier winners span the earlier
labels and later winners are independent even over the whole interval.
Thus contracting the winners outside the interval gives the same
minor there. A swap lifts in both directions. Direct summands also
inherit the induced graph.

For general normalised submodular f, the answer x lists the marginal
increments along the unknown order. Use the [joint forest graph](../batches/JOINT_FOREST.md#finding-the-components-without-the-order).
Write g(S) = f(S) − x(S). This slack is nonnegative by diminishing
returns, and zero on prefixes. Its zero sets are closed under union
and intersection. Put an arc i → j for distinct labels if every
zero set containing j contains i. These arcs go forward. The zero
sets are exactly the predecessor-closed sets, by taking intersections
to find all requirements of each j and then unions.

A cut has no crossing arc exactly when both sides have zero slack,
equivalently f(U)+f(V)=f(E) on its two sides. This implies additivity
across the cut by submodularity, so components can be found and
processed independently without knowing x. On an interval B−A
between two prefixes, the minor has function f(A∪S)−f(A) and
slack g(A∪S). A zero set separating two labels clips to one by
intersecting with B and adjoining A. Conversely a separator in the
minor lifts. Hence the graph is induced, also on direct summands by
additivity. The same observations apply after any number of these
steps. Subtract f(∅) first if necessary.

## 2. A message chosen after the chain is built

Fix a cutoff L ≥ ceil(log₂(2m+1)). For **any** chain C, in each open
gap, including the ends, take the components of the induced graph.
Let U be the union of those of size greater than L. We describe
forecasts given the answer, without giving C to the decoder.

1. Send the mask U. Inside each selected component take a spanning
   tree retaining the arc directions. Send the in- and outdegrees
   in unary per label. These lists together cost at most 4m bits.
2. On the graph induced by U choose any undirected forest realising
   those directed degrees. Its components must be exactly the
   selected components. Indeed number the true components in gap
   order breaking ties arbitrarily. No edge connects different
   components in one gap. Every arc goes weakly forward in component
   number. The sum of head minus tail numbers is determined by
   the degrees and is zero in the original forest. So every decoded
   edge is internal. The edge count forces connectivity in every
   component. This is the [forest certificate](../../LinearMatroid/SealForest.lean).
3. In public component order send one representative's rank within
   this call, using L bits per component. There are at most m/(L+1)
   components. All members forecast that rank. Others abstain.
4. Send the binary tree of actual ranks of the chain insertions.
   Start with the interval of all m possible ranks. Each insertion
   splits its known gap at the inserted rank. Complete unused gaps
   by arbitrary trees on their remaining ranks. The shape with m
   internal nodes costs 2m+1 bits by preorder with null markers.
   Given the public insertion gap, the shape determines the inserted
   rank by the left subtree size. This works as insertions occur.

Pad to 16m bits for m positive. Invalid records can abstain. Although
the true message was selected after the run, each tape independently
defines its forecasts using only earlier public actions. If u is in U,
its representative and u have exactly the same earlier chain labels
below them. This is true even if the representative has not arrived.

## 3. A chain in linear comparisons for one matroid

Enumerate all masks for the basis and all auxiliary tapes above.
Use one unit of mass per record, at most 2^(17m) in total. Process
labels in ID order using [forecast insertion](../prices/FORECAST_CHAIN.md#from-messages-to-marks).
Here are the details for b = 144 and F = 2^b.

Each forecast votes its weight for the slot just before the forecast
rank, using the guessed ranks of earlier insertions. With W total
mass, sweep the slots from left to right. Mark a slot whenever the
accumulated votes since the previous mark exceed W/F, resetting
the accumulator. Fewer than F slots are marked. Binary search the
marked slots, testing their bounding chain labels. On a hit insert
the label permanently. Otherwise omit it and multiply by F the
weight of every record voting in the unmarked run containing its
actual slot. This uses O(b) comparisons per label and at most
doubles total mass per arrival. Empty chains and exterior slots
have their usual sentinel bounds.

Take the retrospective record of Section 2 for this final chain.
All |U| labels were omitted. Each voted exactly for its insertion
slot, so the record has mass at least 2^(b|U|). The final total
mass is at most 2^(18m). Therefore

    |U| ≤ m/8.                                                (1)

This does not promise a short chain, regular gaps or the identity
of U yet. The same proof applies to any public menu of 2^O(m)
possible forward graphs, increasing b by an absolute factor for
a fixed exponent. One chain works simultaneously for all true
graphs on that list.

## 4. Find the residual exactly

Use L = ceil(log₂(2n+1)) fixed at the root. Put the open gaps
and singleton chain elements into alternating buckets, numbered
from zero. Their numbers fit in L bits. Each threshold test
costs at most one comparison by the public order of the chain
and identity checks. A label on the chain has known address.

Run the [stopped split client](SPLIT_CODE.md#the-client). At each
binary prefix split into direct components first. Set aside any
component of size at most L. Otherwise request the next bit of
every member in ID order, then recurse on the zero side by
restriction and on the one side by contraction of the zero side.
At full depth stop. Use a fixed traversal and postpone all terminal
solves until the client completes. The resulting large terminals
are precisely the components counted in U. A component set aside
earlier cannot reconnect or grow inside a smaller interval, by
the induced graph property. Singleton chain buckets never contribute.

For clarity let ℓ = ceil(log₂(L+1)). Given the answer, the transcript
has a description of length at most (6+ℓ)m bits. Use the
[spanning forest code](../batches/JOINT_FOREST.md#sharing-the-split-cost).
Give a vertex potential m times its address read in base four plus
its true zero-based rank. Take the first minimum spanning forest
with edge costs potential differences along arcs. Its directed
degrees cost at most 4m bits and determine it since every realisation
has the same cost, so the first forest with those degrees is the
chosen one. Internal edges of each prefix are cheaper than crossing
edges by base-four separation. Thus the forest spans all prefix
components simultaneously. Give the common prefix length on each
edge in ℓ bits. At each requested component one seed bit propagates
along the tree, flipping just on edges splitting now. At most m
seeds suffice since each level requests only components larger
than L and there are L levels.

A [discounted search](SPLIT_CODE.md#discount-a-completed-path-once)
converts this description into O(mℓ) deterministic comparisons for
one matroid, including m bits for its answer. Briefly give weights
to proposed stopped paths and cache a prefix per label. At an
uncached request every surviving transcript needs that bit. From
the cache follow heavier children while the mass strictly continuing
is more than half the total W. Stop at a descendant with continuing
mass at most W/2 and subtree mass above W/4. Test membership in
this descendant interval with at most two comparisons. On a miss
discard its subtree and ask the requested bit directly if needed.
On a hit cache the descendant and halve surviving records except
those strictly continuing below it. Filter by the returned reply.
Either case leaves at most 3W/4. On a true transcript a halving
finishes the cached work for that label permanently. Thus the true
transcript loses at most m bits, even if some requests are answered
by private lookahead.

Sort each small terminal independently at O(ℓ) comparisons per label
and compute its greedy answer. Recurse from scratch on the large
terminals. All answers combine exactly. By (1) the total volume is
at most 8n/7. This proves the deterministic matroid bound.

## 5. Pay for the answer only once

For arbitrary submodular functions let the actual root answer have
code length h. Repeating its description on every call might lose
the additive dependence on h. Instead maintain a single population
indexed by distinct root answers, initialised with their code masses.
Assume full support, or mix with a fallback code for uncovered
answers. One can use a finite table since there are only finitely
many orders. Keep every update across siblings. At each public call
the restriction of the true root answer is the local answer.
Impossible candidates can be pruned. At the end of each phase sum
all its descendant weights back into their original root records.

Let c be the ceiling of the binary log of total mass divided by
the true root record's mass. It starts at most h for full support,
is nonnegative, and is used only in the proof. Use b = 64ℓ.

* For the chain, branch each record uniformly over its 16m-bit
  tapes. Total mass grows by at most 2^m. The retrospective tape
  earns b r bits where r = |U|.
* For the client, branch each record over its possible transcripts
  conditional on the record, assigning each mass fraction
  2^(−(6+ℓ)m). Enumerate consistent orders if desired. Each
  uncached request multiplies total mass by at most 3/4. For p
  requests this gains at least floor(p/3) bits. The true branch
  loses at most m bits in discounts besides its description.

Consequently the new credit c' satisfies

    c' + 64ℓ r + floor(p/3) ≤ c + (24+ℓ)m.                    (2)

Use a queue of calls with total pending size q. After one call
it becomes q−m+r. Three times the potential c+64ℓ q drops by
at least ℓ m + p by (2) and m,ℓ ≥ 1. This also proves termination
even if one call leaves every label pending. We get

    ℓ Σ m + Σ p ≤ 3(h + 64ℓ n).

All chain work costs O(ℓ Σ m), all client work O(Σ p), and the
small terminal sorts O(nℓ). This proves the additive result.

## Consequences and limits

For a batch of matroids on the same n keys with total rank R,
apply this to the sum of ranks. The winning counts determine every
row answer by [count decoding](../batches/JOINT_FOREST.md#why-just-the-counts-suffice).
A composition of R into n parts costs O(n log₂(2+R/n)) bits.
In particular m set maxima are rank-one rows in the reversed
order, giving a deterministic bound

    O(n (log₂(2+log₂(n+1)) + log₂(2+m/n))).

The same bound orients m specified pairs. The [set maxima question](../../OPEN_PROBLEMS.md#set-maxima)
still asks for linear deterministic comparisons when m=n.
No priority claim is intended.

The [split reporting obstruction](../lower-bounds/CUT_BARRIER.md)
shows why simply improving the coding of the same client cannot
remove the double logarithm. The chain construction itself already
takes only linear comparisons for a matroid.

[Lean](../../LinearMatroid/GapForecast.lean) checks the implication
from the forest certificate to the retrospective insertion slot,
the shrink inequality given the forecast ledger, and the credit conversion in (2) from the two mass bounds, and
the amortised bound over the resulting queue. It uses the existing degree decoder. The full
algorithm and message constructions are written proofs.
[Finite checks](../../scripts/check_gap_forecast.py) cover all
five-vertex forward DAGs, anchor subsets and six thresholds. The
check even permits signed degree differences plus an edge count
in place of the two degree lists.
