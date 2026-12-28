# Learning adaptive lists that only lose options

The [jump histogram](JUMP_HISTOGRAM.md) buys every distinct extremum
in a family of sets. We can stop after the first k distinct answers,
even if the remaining answers would reveal an entire sorted order.
The general rule allows arbitrary memory of earlier choices.

## A comparison theorem

There are m ≥ 1 keys in a hidden strict order. Each of finitely many
independent rows starts in a public state with a set of live keys.
Repeatedly take the earliest live key and update the state by a public
deterministic function of state and chosen key. The new live set
must be contained in the old one minus that key. Stop when empty.
Different rows can share any keys. We want all the ordered lists.

**Theorem.** For any supplied prefix code for the tuple of lists,
on an input with code length h, the expected comparison cost is

    O(m b(m) + h),       b(m) = log₂(2 + log₂(m+1)).

In particular with dᵢ the realised list lengths and Q = Σ dᵢ² we can
use h = O(m log₂(2+Q/m)). No prior bounds on dᵢ are necessary.
The algorithm is always correct. All work apart from key comparisons
is free, including enumerating orders.

The latter code is precisely the [histogram code](JUMP_HISTOGRAM.md#sending-the-caps).
Drop initially empty rows. A common prefix gives identical states,
and every subsequent choice of a competing list was live at the
first difference. Hence the first-difference argument applies.

Here is an example outside the usual jump interpretation. Start
with four keys a,b,c,d. If the first two choices are a,b leave
only c. If they are b,a leave only d. Stop in all other cases
after the second choice. Positive marginal over a set cannot
distinguish those two histories.

## Finding components with the answer still hidden

Given the answer lists we could draw the **trace graph**. At
each choice draw arcs from the chosen key to every other live key
in that row. Take the union. All arcs point forward.

Use the anchor words and size cutoff H from the
[split client](../general/SPLIT_CODE.md#the-client). Process earlier halves
**to completion before starting later halves**. At any block D join
the currently live keys in D for each row into a clique. Take the
components of this union. Process separate components in public
order. At a terminal component sort it immediately and execute the
row updates. Otherwise request the next anchor bit for each member,
then visit the two halves in order. Skip empty blocks.

The key invariant is that for any row meeting a block in live
keys, those keys come before all its other currently live keys.
Initially this is automatic. Passing to a component keeps all
the row's live keys in the block together. A separate component
cannot change this row since it contains none of those choices
and keys cannot reappear. The earlier half precedes the later
half. On returning from the earlier half all its live keys are
gone. These facts prove the invariant and correctness by induction,
including when state changes in the earlier half empty the later one.

**Component lemma.** The computed partition is precisely the
component partition of the full trace graph induced on D.

For each row, previous arcs have their tails outside D. All future
arcs internal to D use currently live keys. Conversely if there are
any such live keys, the row's next choice belongs to D by the
invariant and connects to all the others in one star. Thus replacing
these stars by cliques does not change connectivity. This also
explains why starting the later half prematurely could be expensive.

## Paying for the comparisons

For clarity, the [joint forest](JOINT_FOREST.md#sharing-the-split-cost)
argument needs only the component lemma and the forward arcs.
Choose the first minimum spanning forest of the undirected trace
graph with costs equal to increasing potential differences along
the arcs. Use the anchor word read in base four times m plus the
zero-based position in the order. Send the list code, then each
vertex's signed indegree minus outdegree in the forest in unary.
This costs O(m) additional bits and determines the forest, since
all forests with those imbalances have the same total cost.

At every word depth, within-prefix edges are cheaper than all
cross-prefix edges. Thus the forest spans the induced components
at every depth. Send the common prefix length for each forest
edge in ⌈log₂(H+1)⌉ bits. For each component asking for a bit,
send the bit at its least label. Propagate along the forest,
flipping exactly on edges splitting here. At most m such root
bits are needed since each requesting component has size > H
and there are H levels. Parent components cannot reconnect at
a deeper prefix, so propagation works even with early stops.

Include terminal sort comparison replies inline as they occur.
All fields after the list code have known lengths or are read
by deterministic replay, so this is a prefix code for the whole
interaction. In particular replay knows the updates before
entering later halves. Give each distinct transcript the mass
of its shortest description. Apply the [discount simulator](../general/SPLIT_CODE.md#discount-a-completed-path-once),
performing ordinary sort comparisons directly and filtering
inconsistent transcripts. The cost is O(m + description length)
including the m possible path discounts and the direct comparisons.

For m ≥ 2 take ⌊m/⌈log₂(m+1)⌉⌋ uniform anchors. Their sort costs
O(m), and H = O(log m). A terminal set containing x has size at
most H plus the size of x's anchor cell. The latter has expectation
O(log(m+1)) by the geometric gap bound in
[terminal sorts](../general/SPLIT_CODE.md#paying-for-the-terminal-sorts).
Merge sort and Jensen therefore charge O(m b(m)) expected bits
and comparisons for all terminal sets together. The one-key case
is free. This proves the theorem.

## Menus with different missing answers in every entry

Use the [local endpoint families](JUMP_HISTOGRAM.md#local-comparisons-for-a-menu)
for L candidate bases and a sample S of size m on n labels.
For each x and direction, repeatedly choose the extremum of the
union of unanswered sets and answer all sets containing that key.
Stop after k ≥ 1 choices. This is a shrinking rule, including
the final step that discards everything. Run the two directions
separately. The total squared lengths are at most 2nk².

For each entry A let D(A) be the labels x at which some required
nonempty set for A went unanswered. Count a common bound as
required for every entry if using one. These sets of missing rows
are known after the runs. At all other x combine endpoints as
before. Learn the local cliques on returned endpoints and x if
sampled. Discard impossible known intervals and failed internal
tests wherever available. This preserves a listed optimum.

**Loss lemma.** Two surviving entries A,B have clashes in known
intervals at at least

    |S ∩ (A △ B)| − |D(A) ∪ D(B)|

distinct off-sample labels.

Indeed put D = D(A) ∪ D(B) and apply the
[conflict lemma](../prediction/CHAIN_CONFLICTS.md#two-candidates-give-instructions-for-the-same-label)
to S minus D. All internal checks there hold. The sampled distance
decreases by at most |S ∩ D|. Ignore the at most |D minus S|
remaining bad witnesses. Every other clash persists on restoring
the full sample, since its two separating keys are still present
and adding bounds only narrows intervals. No comparisons on the
smaller sample are needed.

Consequently we may target all surviving pairs with sampled distance
at least t plus their union loss, for t > 0. The same median vote
eliminates them all in total expected cost including preparation

    O(m [b(m) + log₂(2 + nk²/m)] + 1 + (n−m) ln(2L)/t).

This requires no promise. If every entry has at most t/2 missing
labels we can target every pair at sampled distance ≥ 2t. The same
works if only the optimum obeys this bound and we discard entries
exceeding it, under that promise.

For instance take m of order n/b(n), k polylogarithmic in n,
and aimed full diameter εn for fixed ε > 0. For ln(2L) ≤ εm/32,
choose S hitting every pair at distance ≥ εn in at least εm/2
places by the [same union bound](../prediction/CHAIN_CONFLICTS.md#choosing-the-sample).
Take t = εm/4. Then εm/8 missing labels per entry are affordable
in expected linear comparisons. Even one row can have m distinct
answers, making the uncapped squared-length estimate quadratic.
The remaining challenge is to produce suitable menus for arbitrary
matroids or bound the loss on just the pairs that matter.

## Checks

[Lean](../../LinearMatroid/ShrinkingScan.lean) derives distinctness and
the histogram first-difference condition from the state transition
rule. It proves both local arc facts for the component lemma.
The recursive cost and loss arguments above are written proofs.

* `python3 scripts/check_shrinking_scan.py` checks history-dependent tables,
  recursive outputs and induced components against direct execution.
* `python3 scripts/check_capped_menu.py` checks the loss inequality with
  entry-dependent omissions on random binary matroids.

[Stopping keys](CLOSURE_SPAN.md) remove the iterated logarithm for
spanning under closure rules by allowing an earlier stop witnessed
by a subsequence.
