# Two forecasts per group defeat exponential rank lists

[Exchangeable lists](../entropy/EXCHANGE_VIEWS.md) force rare agreement between sparse suborders even when every matched pair can be swapped independently in a basis.

Give each label a list of ranks. Call it a hit if **any** of those
ranks lies anywhere in the open bracket we return for that label.
A hit need not guess the rank of the label, its membership or a
price separating it from any competitor.

There is a deterministic linear-comparison preparation with a choice
of outcomes. Either we can reduce the expected size of the remaining
optimisation problems by solving small minors, or very few brackets
hit their lists. The list length can be exponential in the size
limit for the small minors. Even more, it can depend on the size
of the **actual hidden group** of the label.

The main device turns a whole group's lists into two forecasts.
It uses the common slot from [expiry](EXPIRY.md) and the causal
comparison algorithm of [forecast chains](FORECAST_CHAIN.md).
The pivots do not have to be supplied or sorted in advance.

## 1. A simultaneous, pointwise bound

Use a strict cheap-first order on n ≥ 1 labels, with positions
1 through n. Fix an order of processing the labels. Choose integers
b ≥ 1 and c ≥ 0. Before the comparisons specify up to 2^c rules.
Give each rule the following arguments.

* a basis G and a partition into groups,
* a label x in a group of size g.

It gives at most 2^g candidate integer ranks for x. One rule can
give different lists on every such input. Rules can use all public
data including prior comparisons. Their evaluation is uncharged.

In at most **2bn comparisons** build a sorted chain and leave
every omitted label x with an open bracket between chain elements
or sentinels, containing x. Write I(x) for the integer ranks in
the bracket. The endpoints are known labels, their ranks are hidden.

Take G to be the actual minimum basis and direct its exchange graph
from winners to outsiders. Consider **any** partition satisfying

1. Each group is connected in this graph, ignoring directions.
2. Groups admit an ordering with all crossing arrows forward.
3. The brackets of the omitted labels in each group have a common
   point in real rank coordinates, with sentinels at 0 and n+1.

Then for every rule, counting omitted labels only,

    b · #hits ≤ 12n + c.                                      (1)

The partition and the rule can be chosen in hindsight. Conditions
1–3 concern the completed run. The algorithm receives neither G
nor the partition. Section 2 gives a useful such partition on
every input. Singleton groups alone would make (1) easy.

### Compress the successful forecasts

In one group take the union U of all its lists. Let t be a common
point. Select the greatest entry ≤ t and the least entry ≥ t,
when present. Every bracket containing t that meets U contains
one of the two selected entries. Indeed between any witness z
and t lies the selected entry on z's side. The selected entry
need not have been proposed for this particular label. Empty
groups of omitted labels require no forecasts.

The union contains at most g·2^g ranks. Each choice including
absence costs at most 2g bits, since g·2^g+1 ≤ 2^(2g).
One bit per label chooses the successful side when there is a
hit. These choices amount to 5n bits across the whole partition.
There is no need to encode a separate successful index at each
label. Real points can be replaced by half-integers since the
endpoints are integral.

Here is the full decoder tape.

* Send G in n bits and the undirected endpoint degrees of a
  spanning tree in each group in at most 3n bits in unary with
  terminators. Any forest in the graph with those degrees works.
  Indeed the sum of head minus tail group indices is determined
  by degrees since the orientation is bipartite. It is zero and
  every term is nonnegative. Thus no decoded edge crosses groups.
  Acyclicity and the edge count recover the entire partition.
  This is the [forest decoder](../../LinearMatroid/SealForest.lean).
* Send the rule index in c bits and the 5n bits above. The decoder
  can now compute one rank forecast per label before seeing any
  comparisons.
* Send the [insertion tree](PRICE_CHAIN.md#2-the-rank-bill-is-linear-even-for-adaptive-retention)
  completed to n nodes in 2n bits. Its preorder shape with nulls
  has 2n+1 bits and the last bit is fixed. The root in each current
  gap determines the next inserted rank from its left subtree size.
  Unused gaps can be filled arbitrarily at the end. Thus the ranks
  of earlier insertions are available causally on the true tape.

Pad to exactly 11n+c bits. Run the forecast algorithm with one
unit per string of that length. A proposed rank predicts the gap
just before it, counting retained ranks strictly smaller. Sweep
gaps and mark whenever accumulated forecast mass exceeds a 2^(-b)
fraction of total mass, resetting at a mark. Search the fewer than
2^b marks by binary search. On a hit insert at the identified gap.
On a miss return the intervening run of unmarked gaps as the bracket
and multiply by 2^b the mass of each tape forecasting into that run.
Invalid tapes may abstain. Total mass at most doubles per arrival.
A rank strictly inside the bracket forecasts into the run, including
when it is an internal pivot rank. The tape above gains b bits per
list hit, proving (1). This use of hindsight works because **all**
tapes participated in forming every bracket.

The same argument works for lists of **final chain slots** instead
of absolute ranks. Use slot indices 0 through q for q final pivots.
Specify q in the rule index, costing ceil(log₂(n+1)) extra bits.
Encode the shape of the q actual insertions in 2q bits after dropping
the last null, padding to length 2n. Each arrival
then knows the final indices of the inserted pivots from the tape.
A proposed slot predicts the number of current pivots with index
at most that slot. Use closed intervals of possible final slots in
the two-forecast argument. The final indices do not say which
labels will be inserted at those indices.

## 2. Convert hits into a saving in recursive volume

Fix an integer a ≥ 1. Allow up to 2^a ranks per target without
any group size qualification. In section 1 use these lists only
in groups of size greater than a, giving empty lists elsewhere.
Count an inserted label as an automatic hit. For the following
distinguished partition let H be the largest hit count over rules,
including hits in small groups with the original lists.

On the final chain use the [expiry sweep](EXPIRY.md) at G. Give
each omitted vertex the interval of slots of its reported bracket,
and each pivot the singleton slot immediately before itself. Actual
slots count strictly cheaper pivots. Each group is connected, all
crossings are forward, and its date is a common slot. The open
real gap between consecutive pivot ranks at that slot lies inside
all its omitted brackets, even when no integer lies in the gap.
Thus this partition qualifies for (1). With q pivots and M labels
in groups of size at most a,

    H ≤ q + M + (12n+c)/b.

The algorithm finds an observable f ≥ 0 with

    H ≤ 5f + (85n+c)/b.                                       (2)

It uses O(bn) comparisons including the chain. Given the answers to
disjoint local solves of size at most a, of total volume O(bf),
another expected O(n) comparisons and recursive solves of expected
total size ≤ n−f recover the exact optimum. All expectations here
are on each fixed order. Neither H nor M is an input.

For detail, use the [group replay progress step](../entropy/GROUP_REPLAY.md#pay-for-small-groups-only-on-progress)
with η=1/b. Chain sandwich gives at least q−ηn certified decisions.
The expiry probes certify every crossing at G outside ηn exceptional
vertices. Maximise the [row score](../certificates/ROW_BLOCKS.md)
z=w−3h in either polarity, over w retained rows and h suspended
columns, with unverified components of size at most a. The true
small groups witness z ≥ M/2−35ηn by keeping their majority polarity,
dropping exceptional rows and suspending exceptional columns.
Allow the row option only at z ≥ ηn. Choose f as the larger of the
certified count and the available z/2. Then q ≤ f+ηn and
M ≤ 4f+72ηn. If choosing rows, the local volume is at most n ≤ 2bf.
The half-sample and restoration step gives the claimed recursive
sizes. Otherwise fix the chain certificates. This proves (2).
At f=0 the reduction can leave the problem unchanged.

For example, on every minor suppose some rule has at least γn hits
on the resulting brackets for fixed γ>0, c=O(n) and b large enough
that (85n+c)/b ≤ γn/2. Then f ≥ γn/10 and geometric recursion gives
exact expected O_γ,b(n(1+A(a))) comparisons, with A(a) the worst
exact rate through size a. The number of hits can be witnessed by
different rules on different orders. Widths alone give one simple
rule by taking equally spaced ranks. The more general target is to
find predictions exploiting the group's unweighted structure.

## 3. What a counterexample to linearity would require

Use the [hard split priors](../rivals/HARD_SPLITS.md) with rate R
diverging. Take b tending to infinity with b=o(R), c=O(n) and a
with A(a)=o(R). For example a may be a tower of twos of height
floor(√R) by the [general bound](../general/FUTURE_TREES.md). Allow
o(nR) expected preliminary comparisons and choose the rules from
their transcript P. The deterministic construction forces

    E H = o(n).

Indeed the [small-group bound](../entropy/TOWER_REPLAY.md#paying-for-small-groups)
with η=1/b gives E(q+M)=O(n/b + (E cost(P)+bn)/R)=o(n).
It uses the record's own decision price. The deterministic brackets
are sufficient there, since only a certified growing chain, the
expiry probes and the small local solves enter that bound. Apply
(1) to the remaining groups. Even for fixed b the expected fraction
is O((1+c/n)/b)+o(1).

**A marginal consequence.** A conclusion
about lists designed *from the resulting posterior* would be circular
if changing the lists changed the search. We can remove that issue
by using the posterior [high-surprise search](../entropy/PROBE_REPLAY.md#4-generating-fresh-answers)
instead. Use m=⌊√R⌋ bits of surprise and O(m) comparisons per target.
Keep the expiry partition Γ. For *every* rule, including one designed
after the algorithm has been fixed, E H=o(n) for c=O(n).

To see this, give the decoder the same 11n+c bits, a hit mask and
the insertion mask. On marked noninsertions predict the unique
report containing the forecast gap. At all other steps use the real
conditional report law given the public history and P, ignoring
the decoder tape. Each marked report is light and saves at least m
bits. The resulting sequential probabilities for each tape and
mask have sum at most one. Mixing uniformly over the 13n+c bits
and comparing cross-entropy with actual entropy gives

    m E [marked noninsertions] ≤ 13n+c.

Here mark exactly the large-group hits for the best rule. The
small-group bound still applies. This proof even allows c=o(mn).
It does not charge logarithmic cost per label to name a candidate.

In particular for a uniform independent label X, given X,P,G,Γ,
the conditional probability mass of the **2^a most likely actual
ranks** of X tends to zero in expectation. Otherwise those lists
would hit the brackets. The same holds for its final pivot slot.
Even given extra advice with o(mn) bits the conclusion persists,
by indexing a table for each advice string. Consequently the mean
conditional rank entropy is at least (1−o(1))a bits, since all
probabilities outside the top list are ≤ 2^(−a). The list statement
is stronger. One can even use 2^g guesses on each group of size g
in section 1, though the uniform conclusion here uses only g>a.

## 4. Joint information in the group slots

In the high-surprise experiment above, select **any** subcollection
of Γ, even in hindsight. Let U be its union. In each selected group
choose any final slot common to its brackets, and let Z be the vector
of these slots in canonical group order. Define W to be the ordered
sequence of report indices outside U, each padded to m+5 bits.
An index describes the outcome in the current report menu. It gives
no pivot IDs or actual weight values. Let S specify the insertion
mask, the shape of the q actual insertions and the indices of the
insertion reports. Then

    H(Z | P,G,Γ,U,S,W) ≥ m E|U| − o(mn).                       (3)

No independence is assumed in choosing U or Z. For example, choose
just the groups with the shortest proposed descriptions.

To see this, H(T | P) ≥ m(n−E q) for the whole report transcript T.
Given P, the masks G,U, the partition Γ and S cost O(n)+(m+5)E q
bits together, using the forest degrees for Γ. Also W costs at most
(m+5)(n−E|U|) bits when U is given. Given all of these and Z,
replay the reports chronologically. At a selected noninsertion,
project the supplied common slot to the current chain by counting
the already inserted pivot indices at or below it. This falls in
the reported run, which determines the entire report. Use S on
insertions and W elsewhere. The insertion shape gives the next
pivot's final index once its gap is known. This reconstructs T.
Subtract the costs and use E q=o(n), m tending to infinity.

For U the whole ground set, taking the canonical expiry dates gives
equality to within o(mn), since T and G already determine them.
For U just the groups larger than a we have E|U|=n−o(n). Thus a
vector of **at most n/(a+1) integers** still carries (1−o(1))mn
bits even after giving away all other report indices. The cost of
one date per group is a real obstacle for this particular search.

Thus the possible rank locations must remain extremely dispersed
even **after** revealing the optimum and the groups. The
[unordered-pair result](../entropy/PROBE_DICTIONARY.md) addressed
predicting which comparisons would be made. Here we can hit with
a rank anywhere in the final reported interval, even one unrelated
to a queried pair. The open issue is whether a matroid can sustain
this dispersion at every successive scale.

[Lean](../../LinearMatroid/BracketLists.lean) verifies the two
forecasts, alphabet size and progress arithmetic. The
[forecast ledger](../../LinearMatroid/ForecastChain.lean),
[insertion tree](../../LinearMatroid/GapTree.lean) and
[expiry sweep](../../LinearMatroid/Expiry.lean) have separate
proofs. The end-to-end reduction and entropy bounds are written proofs.
