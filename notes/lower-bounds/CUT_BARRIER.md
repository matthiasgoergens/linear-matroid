# Learning all the interval splits really costs a double logarithm

[Symmetric satellites](../batches/TWIN_CUTS.md) force the double logarithm
even for a fixed fraction of progress on connected binary matroids,
allowing bounded-size circuit and cocircuit moves between cuts.

The [one-forest algorithm](../general/SPLIT_CODE.md) spends up to log₂ log₂ n
bits per label describing when its forest edges split. Could a better
choice of cuts, or a joint code for their times, eliminate this cost?

**Theorem.** For any fixed A > 0, on some nested matroids, and also
on cycle matroids of simple graphs, the following task costs
Ω(n log log n) expected comparisons. The bound holds even for
randomised algorithms, with a fixed distribution of strict orders.

* Split into connected components for free at every stage.
* In a component larger than (log₂ n)^A, choose **any** nontrivial
  cut of its actual weight order into earlier and later labels.
  Report the two label sets. Recurse on restriction to the earlier
  side and contraction of that side for the later one.
* Stop once all components are small enough.

Different components may use completely different cuts. Even a
helper seeing the order cannot choose valid reports with entropy
o(n log log n). The upper bound matches by the one-forest search,
followed by terminal sorting wherever necessary.

The **optimum can be fixed and public** throughout. The difficulty
comes entirely from asking which labels parted company at each cut.
These examples distinguish reporting from optimisation.

## A family of orders

Take 2^d locations in binary order, numbered from zero. For each
bit b = 0,…,d−1, location x has neighbour x XOR 2^b. Put
s = d^⌈A+1⌉ and m = ds. At each home x provide

* 4m resident winners and m resident losers,
* m satellites, of which s go to each neighbour.

Each location receives m satellites, so occupies exactly 6m positions.
Thus n = 6m·2^d and m exceeds (log₂ n)^A for large d. Fix the
satellite IDs going left as one pool and those going right as another,
with sizes dictated by x. The former win, the latter lose. Assign
destinations uniformly subject to the counts, independently by pool
and home. At a location list residents in winner-then-loser order,
then arriving satellites, breaking remaining ties by ID.

Write Z for the vector of destination bits of all N = m·2^d satellites.
It is determined by the order. Its entropy in bits satisfies

    H(Z) ≥ N log₂ d − O(N).

Indeed before fixing left and right pools the number of assignments
per home is m!/(s!)^d ≥ (d/e)^m. Fixing the pools divides this by
at most 2^m by symmetry. Here log d = Θ(log log n).

## Two ways to keep the residents connected

We need three properties of the fundamental exchange graph at the
specified basis G of winners.

1. The resident sets at any nonempty collection of intact locations
   together induce a connected graph.
2. Each satellite has an edge to a resident at its **home**.
3. Every edge joins a cheaper winner to a dearer loser, so G is optimal.

**Nested matroid.** Impose an upper quota on each prefix of home
groups equal to its number of specified winners. Use the full quota
as rank. A winner from home i can be exchanged with a loser from
home j precisely for i ≤ j, by tightness of every prefix. Every
winner lies at or before its home and every loser at or after it.
Within each home resident winners precede resident losers.
All three properties follow.

**Simple graph.** Use the winners as successive edges of a path,
by home, with left-going satellites first within their home.
Each loser at home j is a chord from the initial vertex to the
vertex just after a distinct resident path edge of j chosen among
its last 2m resident edges. Assign one resident chord in each home
to its very last path edge. There are at most 2m such losers.
The chords are distinct and span at least two edges. A chord
exchanges with exactly the path edges in its prefix. All are cheaper.
The last resident chord sees all winners up to this home.
Every other chord sees at least the first 2m resident winners there.
This proves the properties even for a simple outerplanar graph.

## Follow only the component with intact locations

As in [the split code](../general/SPLIT_CODE.md#counting-transcripts), each
child exchange graph is induced on its labels. Thus as long as
whole locations remain in a weight interval, all their residents
are in a single component. It contains every satellite of those
homes still in the interval, by its home edge. Its size forces
another cut.

Start at the full rank interval. Follow only the component just
described. Extend its reported cut to a cut of the rank interval
anywhere between the last earlier and first later label of that
component. In each resulting interval with intact locations follow
the corresponding component recursively. All intact locations there
were intact at the parent, so the required residents and surviving
satellites are still present. Ignore every other branch of the
computation. Complete to single rank slots arbitrarily wherever
no intact location remains.

Send this auxiliary ordered binary tree with n leaves in O(n) bits
by preorder node tags. **No label permutation is sent.** Leaf counts
give numerical cut positions. Given the reports the decoder can
follow the same components by their resident IDs. Interleaving cuts
on different components is immaterial.

## Charge one direction of each cube edge

Use zero-based rank slots. A cut's location c is the location of
the first slot on its right. For neighbours x < y differing in bit b,
consider the first cut breaking the contiguous span from the beginning
of x to the end of y. Then x ≤ c ≤ y. All three are in one aligned
dyadic block of width 2^(b+1), with x and y in opposite halves.

Choose the endpoint a in the half opposite c. The highest differing
bit of a and c is exactly b. Charge all s satellites sent from a
to the other endpoint z. This charges exactly N/2 satellites.
The decoder is sent the charged IDs as an N-bit mask.

For a charged satellite the decoder follows the rank tree with
its home a until a cut splits that location internally or sends
the satellite away from it, whichever occurs first. Up to and
including this cut its reported side is available by the intact
location argument. The decoder now has at most **three choices**
for its destination.

* If this is the first cut breaking the span, take the highest
  differing bit of a and the cut location and flip it in a.
  Skip this choice if the two locations coincide.
* Otherwise use the first and last locations of the rank interval
  **before** the stopping cut.

Indeed no earlier cut outside the span can stop the decoder. At
the first cut breaking the span the charged home differs from c.
If the satellite stays with the home, the cut must pass through or
abut its destination z = c. The surviving interval therefore has z
as an extreme location. Every subsequent subinterval still containing
the satellite retains z as an extreme until the decoder stops.
This handles cuts between individual labels within a location,
including cuts that only trim one side of a destination.

For example, locations 001 and 101 differ in the leading bit.
If the first cut starts its right side in 011, charge the satellites
from 101. The report sends them left. Flipping the leading bit of
101 recovers 001, regardless of the other destinations.

## Counting and consequences

Given the reports T, send the tree, mask, two bits per charged
satellite and ⌈log₂ d⌉ bits per uncharged satellite. We recover Z.
Thus

    H(Z | T) ≤ (N/2) log₂ d + O(n),
    H(T) ≥ (N/2) log₂ d − O(n) = Ω(n log log n).

This is asymptotic. For moderate d the linear subtraction may
make the displayed bound vacuous. A counting argument below also
handles algorithms allowed to return invalid reports.

Fixing the coins of a zero-error comparison algorithm gives the
same argument for every deterministic tree. Its comparison answers
are a prefix code determining its reports. Average over the coins.
The lower bound also applies when the reports are internal and
computable from the comparison trace. An algorithm that sometimes
cuts a disconnected union can simulate the component version by
restricting its cuts to each component and skipping trivial cuts.

Consequently the [one-forest bound](../general/SPLIT_CODE.md) is tight for
this task. To use that upper bound, suppress cuts with an empty
side, stop early if desired and refine any remaining oversize
terminal sets using their sorted order. With sorted random anchors,
the expected terminal sorting bill is O(n log log n). Anchor IDs
are independent of the order and their sorted order costs O(n)
bits. For the original anchor client the residual terminal
**report** cost when A is large can be bounded even more sharply.
For A ≥ 3 a union bound over starting positions gives probability
at most n exp(−k(⌊(log₂ n)^A⌋−1)/n) of an oversized cell,
since all but its first position must avoid the sample.
Even sending the full order on failure then costs o(n) in
expectation. Thus for this choice of construction the lower bound
already applies to the anchor transcript conditional on sorted
anchors, before terminal sorting. The degrees, basis and root bits
use O(n) bits, so the split times really can carry Ω(n log log n)
bits jointly.

The next step needs to let labels leave a component **without
reporting their side at each intervening cut**. On these examples
it is enough to compare against a home resident or certify the
proposed basis directly. A jump that still determines the full
sequence of earlier sides does not escape the lower bound.

[Lean](../../LinearMatroid/CutBarrier.lean) checks the dyadic charge,
uniqueness of its scale, boundary and persistence lemmas.
[Tests](../../scripts/check_cut_barrier.py) exercise the three-choice decoder
with arbitrary within-location orders. The entropy argument,
graphic construction and reduction to one rank tree are written proofs.
The formal nested proof below dispenses with transmitting the tree.

## Robustness to settling labels early

Allow the algorithm to remove individual labels at any time by
contracting winners or deleting losers, without reporting any
more interval decisions for them. Even give these decisions for
free. Count only such individual removals, not the ordinary passage
to the two child minors or finishing a small component. Let R count
the removed labels, and include the removal choices in the transcript.
For the same two examples the argument gives

    H(T) ≥ (n/12 − E R) log₂ d − O(n).

In particular settling n/24 labels this way still leaves a double
logarithmic lower bound. At linear cost the algorithm must bypass
the split reports for at least n/12 − o(n) labels in expectation.

Here is why an adaptive choice of removals cannot cut through a
few strategic vertices. For analysis mark **all** removed IDs from
the start, even if their removals will happen in different branches
much later. This mask costs at most n bits. Call a home damaged
if at least m of its residents are marked. Ignore damaged homes as
sources of charges. Keep all numerical rank slots, including those
of marked labels and damaged homes.

For a healthy intact home use only its unmarked resident losers
and its unmarked winners among the first 2m resident path edges
(the same fixed subset in the nested construction). At least one
loser and more than m winners survive. These groups form a connected
core across every collection of healthy intact homes. Every unmarked
satellite of each such home has an edge to its core. This uses the
fact that **every** resident chord sees the first 2m resident edges
of its own and all preceding homes. The chord reaching the last
edge can disappear without harm.

The graph on the remaining labels is still induced after each
individual removal. Contracting a basis element preserves precisely
the other basis exchanges, and deleting a nonbasis element does
the same. Follow the component of the surviving cores in the rank
tree. While any healthy location remains intact, this component
cannot finish even after all permitted removals. At the next cut
it still contains every unmarked satellite of these homes in the
interval. Therefore the same decoder works for every charged,
unmarked satellite with healthy home. A damaged destination causes
no problem, since the argument uses the home alone.

A damaged home costs at least m marked residents and loses at most
m charges. Each marked satellite costs at most one further charge.
Consequently at least N/2 − R charges remain decodable. Send the
retained mask as before and use full bit indices for all others.
Taking expected description lengths proves the displayed inequality.
For randomised comparisons condition on the coins throughout and
average the inequality for the conditional entropies. The removal
schedule can depend on earlier comparisons, but cannot depend on
extra uncharged advice when converting entropy to comparisons.

## Even polynomial terminal sizes

For any fixed 0 < α < 1, replace s by 2^⌈βd⌉ with β > α/(1−α).
Then m > n^α for sufficiently large d and log d is still
log log n up to an additive constant. All counts and the robust
proof are unchanged. Thus even allowing arbitrary solvers for
components of size n^α fails to save this strategy if too few labels
can bypass the reports. This statement concerns this new choice of
parameters, with the same two matroid constructions.

## Lean scope for the nested instance

[HomeQuota](../../LinearMatroid/HomeQuota.lean) gives a rank oracle on
lists. For each prefix boundary take the number of public winners
before the boundary plus the number of queried labels at or beyond
it. Minimise over boundaries, counting distinct ground labels.
The empty prefix charges the size of the queried set, so a subset
has full independent rank exactly when it meets every prefix quota.

Lean proves the rank laws, that the designated set is a basis,
and that a winner x exchanges with a loser y exactly for
home(x) ≤ home(y). It proves `wins` for injective orders satisfying
the required inequalities and `together` for cuts constant on the
surviving exchanges. These statements allow arbitrary locations
and label counts. [CutOrder](../../LinearMatroid/CutOrder.lean) proves
the required order and injectivity on the ground set.
[CutOrder.public_optimum](../../LinearMatroid/CutTail.lean) applies the
ground-set version of the winner criterion to every family member.

### Lean interface for the intact locations

[TrackedExchange](../../LinearMatroid/TrackedExchange.lean) proves a
general invariant for a cut respecting all exchanges. Each child
has exactly the induced exchange graph of the original basis,
even if the two lists in the report are arbitrarily reordered.
Restricting to a component has the same property. A component
contains both or neither endpoint of every current exchange.

[CutWorld](../../LinearMatroid/CutWorld.lean) applies this to the nested
family in [CutFamily](../../LinearMatroid/CutFamily.lean). In a complete
location its first resident wins and its last loses. The first
resident of any earlier complete location exchanges with the last
resident of any later one. Thus all complete locations stay in
one component. Every surviving label from one of those homes
exchanges with at least one of its two extreme residents. This
also accounts for the travelling satellites.

`CutFamily.world` supplies the decoder invariant given the position
bound and strict order on exchange edges. It only applies to reports
of recursive cuts. An algorithm outputting the optimum alone has no
obligation to generate these reports.


## How often can a fast algorithm get the reports right?

On the nested family, require at most one distinct report per
component support. A genuine recursive execution satisfies this
since each child is strictly smaller and siblings are disjoint.
This condition rules out dumping every possible cut in a single leaf.

[CutFollow](../../LinearMatroid/CutFollow.lean) reads the reports directly.
Follow a satellite with its home until a cut separates them or
splits the home. The three candidates come from the nearest resident
location on the satellite's side of that cut and the last split
resident location seen on either boundary of the current interval.
A cut can split the residents of at most one location. For every
pair of opposite journeys along a cube edge, the decoder gets at
least one destination on its list. Thus at least N/2 satellite IDs
can use a three-way choice. The rest can name a bit explicitly.
[CutBound](../../LinearMatroid/CutBound.lean) bounds the number of advice
tables per transcript by 4^N d^(N/2), including the choice of IDs.

There are at least (d/6)^N inputs. For a fixed seed there are fewer
than 2^(t+1) transcripts of length at most t, even without requiring
a prefix code. Count only inputs producing correct reports in this
budget. Their fraction is at most

    2^(t+1) 4^N d^(N/2) / (d/6)^N = 2^(t+1) (576/d)^(N/2).

In particular take d ≥ 576·2^e and t + k + 2 ≤ eN/2. Then at most
2^(−k−1) of inputs are both fast and correct. Invalid reports on
the other inputs need no decoder. Averaging over seeds, **some
fixed input** has probability at most 2^(−k−1) of a fast success.
If success on each input is at least 2/3, taking k = 1 gives
probability at least 5/12 of exceeding t comparisons on that input.
This proves the same asymptotic expected lower bound with error.

[CutOrder.fast_success and coin_tail](../../LinearMatroid/CutTail.lean)
prove the finite inequalities for threshold below 5m and, in the
second theorem, a finite list of seeds with repetitions. The general
averaging argument, asymptotic consequences and variant allowing
individual removals are written proofs. The probability bound concerns
reporting all required cuts. On precisely these inputs a solver can
return B without reading a single weight.
