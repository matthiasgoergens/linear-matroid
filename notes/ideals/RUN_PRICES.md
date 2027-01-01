# Large quota sets via runs of membership

[Counting private runs](RUN_PACKING.md) gives linear expected comparisons for bounded p-th moment of the column run counts, for any fixed p > 1.

[One price per group](INTERVAL_PRICES.md) removes the additive cost per row under a bounded number of runs per label, at the cost of solving much smaller minors.

Order the f rows of an upper-quota presentation of a matroid on
n labels. In each column count the runs of ones, and let R be the
sum. The order is public and unrelated to weights. We can minimise
R by free search. Equivalently twice R is the sum of the sizes of
successive symmetric differences, starting and ending at the empty set.

**Theorem (written proof).** Write H = 1 + log* n, L = ⌈H log₂(2H)⌉.
For fixed C and η > 0, if R ≤ n 2^(CL), exact minimum basis
optimisation uses expected

    O_{C,η}(n + f L^(1+η))

weight comparisons on every input. This includes arbitrary minors at
the original parameters. In particular f = O(n/L^(1+η)) gives linear
comparisons. The rows can have arbitrary sizes and overlap. As always
the quotas must actually define a matroid. No machine time bound follows.

For instance, a label available throughout an interval of rows costs
one run, even if the row order sees Θ(nf) incidences overall. Multiple
intervals per label are allowed. The [local prices theorem](LOCAL_PRICES.md)
gave this comparison bound for rows of size 2^O(L). Simply cutting
large rows into small pieces fails to count the hidden owners correctly
when many rows are large. The proof below cuts up *ranges of row IDs*
instead. For the prediction step one can also cut a public row into
small pieces when the **total incidence** is small, since each piece
inherits its row's upper bound on incoming exchange prices.

## The combinatorial problem

Give each row a distinct hidden priority. Each label chooses the
earliest incident row in priority order, its owner. We want to group
labels by owner. Knowing just the owner histogram suffices to describe
this assignment by the [minimum histogram argument](UNORDERED_PRICES.md).
But a group could draw its members from anywhere. The sorted probes
in the local algorithm need small **public** neighbourhoods.

We give each run [l,r] four public chunks of at most B labels each.
For any priorities we can choose one chunk per owned label, using
its run containing its owner, such that the total number of distinct
(owner, chunk) pairs used is

    O(f + (R+f)(1 + log₂ B + log* (R+f+2))/B).                (1)

Chunks are tagged by the list they came from. Empty columns are
ignored. Even if each label has many runs, there is only one run
containing a given owner. The bound holds also for an arbitrary
subset of the targets. Assume f ≥ 1 and integer B ≥ 2.

## Four public lists per run

Use row indices starting at zero. Split every list into consecutive
chunks of B entries, the last possibly shorter. Ties are public.

* Sort all runs by left endpoint. Separately sort by right endpoint.
* For each run let d be the largest power of two at most r−l+1.
  Group runs by d and a = d floor(l/d). Within each cell (d,a)
  make two lists, again by left and right endpoints respectively.
  Every run in this cell contains c = a+d−1.

The proof uses the Cartesian tree on the rows, rooted at the
earliest priority with the two subintervals treated recursively.
Put one token at each row and one for every run endpoint there.
Write W = f+2R, w for a node's subtree mass, h = 1+⌊log₂ w⌋,
and s for the smaller child mass, counting empty children as zero.
Every run owned by i lies inside i's subtree and contains i.
Indeed it cannot cross an earlier ancestor. We use two cases.

**Small side, s ≤ B h³.** If the left child is smaller use the
global left list, otherwise the global right list. The relevant
endpoints are in that child or at i. In a sorted list that interval
touches at most 2+(s+tokens at i)/B chunks. We may count unrelated
runs in this interval too.

**Large side, s > B h³.** Use the cell lists. For an owner i ≥ c,
use the right list. The owner is the minimum priority on [c,r].
As r increases this minimum changes monotonically in priority.
Consequently each such owner uses a single contiguous region of
the list, allowing irrelevant runs in between. The enclosing regions
for different owners are disjoint. For i < c use the left list
and the minimum on [l,c]. Summed over all cells, the region lengths
cost at most 2R/B after division by B. The rounding cost is O(h)
per large node. Indeed d ≤ w, and for each d at most three multiples
a can have a ≤ i < a+3d. There are at most h scales.

## Why neither case runs up a logarithmic bill

At every small node charge one unit to each token in its smaller
child. For a given token the successive charging subtree masses x
fall at least by half and the next is at most B(1+log₂ x)³.
There are O(1+log₂ B+log* W) charges. Indeed put u = log₂ x.
Two steps give at most B(1+log₂ B+3 log₂(1+u))³. For u ≥ K B²
this is at most u for an absolute constant K, since B ≤ √u and
log³ u = o(√u). Thus two steps above the cutoff reduce x to
at most log₂ x. Below it one step leaves O(B⁷) and halving
finishes in O(1+log₂ B) steps.

At every large node distribute h units uniformly over the s tokens
of its smaller child. A token gets less than 1/(B h²). The charging
masses at least halve, so the positive integers h are distinct on
this path. Total cost is at most 2/B per token. Adding the two
bounds and the endpoint and rounding charges proves (1).

## Transfer to comparisons

Use the same H,L throughout. Assume 1 ≤ f ≤ n, since otherwise
the answer is free or the general solver suffices. Set
B = 2^⌈(C+10)L⌉, taking C ≥ 0. Then (1) is O(F) for
F = f + ⌈n/L³⌉. In a minor of size v ≥ F keep the same rows
with residual capacities and restrict to the surviving columns.
Runs never increase and R ≤ v 2^O(L).

At the true optimum choose tight rows before all other rows, sorted
by last winner position, breaking ties publicly and using zero for
an empty winner set. Each loser y has a tight row whose winners
are all cheaper than y by the fundamental circuit argument in
[local prices](LOCAL_PRICES.md#an-exact-bound-for-quota-presentations).
The owner therefore has this property too. Every exchange source
into y belongs to its owner's row by tightness. Thus **any loser
of the same owner** lies above every such source.

Use the local predictor with fibres given by the (owner, chunk)
pairs above. Records send the loser mask, owner counts on losers
and two bits per loser selecting a list. This is O(v) bits since
f ≤ v. Recover each owner by the histogram, then its run and chunk.
Only the true record needs the bound (1). Each label has a public
list of possible peers from all its chunks. The sum of list lengths
is at most 4RB = v 2^O(L). Drop targets with lists larger than
2^(DL) for sufficiently large constant D, at cost at most εv/5.
Send the histogram on remaining targets. Dropping targets cannot
increase the number of occupied fibres.

Sample min(v,⌈K max(v/L,F)⌉) labels. As in the local proof the
expected initial loss per fibre is at most (v+1)/(sample size+1),
or zero by using the actual keys for a full sample. Choose K large
for the desired constant error. Batched pair comparisons on sampled
peers, sorted row probes and grouped prediction give εv expected
misses for O(v+FL) expected comparisons. All forecasts use only
sampled peers within the chosen fibre. The actual row priorities
and Cartesian tree are never computed.

Use the [same stopped square recurrence](LOCAL_PRICES.md#an-exact-bound-for-quota-presentations)
with F replacing f. Reduce η to at most one if needed. The bound
O(n+F L^(1+η)) gives the theorem since the extra ceiling term costs
O(n). The result still leaves arbitrary incidence patterns open.

[Lean](../../LinearMatroid/RunPrices.lean) checks the cell geometry,
running minimum rules, boundary rounding and child descent arithmetic.
The tree summation and comparison reduction are written proofs.
The [exhaustive checker](../../scripts/check_run_prices.py) uses all
intervals and every priority order through seven rows. It also forces
the cell rule and a mixed rule independently of the size threshold,
checking disjoint regions and the pre-summation chunk budget.
