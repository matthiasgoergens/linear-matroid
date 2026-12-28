# Learning from nearly full sets in an arbitrary matroid

Fix any matroid, a strict cheaper-first order P and a public tree on
m of the labels. All other computation is free. The tree can be
chosen after earlier comparisons. Call y **covered** if some node S
containing it satisfies both tests just before y arrives.

* The earlier labels of S span y.
* Their rank is at least r(S)−k.

**Theorem.** For any fixed δ > 0 there is a deterministic procedure
using Oδ(m log₂(2+k)) additional comparisons. For every consistent
order Q its greedy basis contains at most δm covered labels. No
independence description by tree quotas is assumed. The algorithm
need not know the matroid or return the covered set.

More generally let each node have d ordered lists partitioning its
children. Allow S to take the whole subtrees of any union of one
prefix per list, including empty prefixes. The cost becomes

    Oδ(m log₂(2+d+k)).

This combines [full rows](PREFIX_UNIONS.md) with [extra rank](RANK_SLACK.md).
The slack is measured at the actual moment of rejection. The span
can use earlier losers and need not include any particular member of
the global basis. A fixed number of extra ranks can be spent *again
at every node*. There is no charge for adding their deficits.

## Example

Take the direct sum of h independent pairs of parallel elements and
an extra coloop. Use just a root over all labels, and put the coloop
last. Send one member of every pair, then the other members. At k=1
all h second arrivals are covered. No pair's fundamental circuit
fits in a node of rank at most two when h > 1. The root only becomes
full at the very end. This separates the tests on this public tree.
The example is of course easy with a tree chosen around the pairs.

## What happens as regions grow

Write w(x) for the position in P, starting at one. Use times t from
zero through the number of labels. For a set S let Eₜ(S) be its labels
with w ≤ t. At each time allow disjoint active regions S, each a
permitted row. They may grow, merge and appear, and every old region
must be contained in some region at each later time. The proof only
needs the following rank bound for each active region,

    r(S) − r(Eₜ(S)) ≤ K.

For a tree take the maximal nodes satisfying the bound at K=k.
For prefix rows take at each node the union of all its rows of
deficit at most k, then retain only maximal nonempty unions. These
unions use prefixes and grow with time. They are laminar across
nodes because a row takes each child entirely or misses it. Each
union needs at most d constituent rows, one attaining each longest
prefix. Its deficit is at most K=dk. Indeed extend the early part
of each constituent to span it using at most k extra labels. Their
union of additions works for the whole union. Every original witness
is contained in an active region at the time it works.

A label is **reached** at time t if it has arrived or belongs to an
active S and is spanned by Eₜ(S). Reaching persists. Write p(x)
for the first such time. The labels y reached strictly before their
arrival include all the covered labels. Take W = {x : p(x)=w(x)}.
Some members of W may be global losers.

For each y reached early choose the active region S at t=p(y).
Two facts make the comparison bound work.

1. **A common source of witnesses.** W ∩ Eₜ(S) spans y. Indeed
   every earlier arrival z in S outside W was itself reached from
   labels arriving by p(z) < w(z). Its region then is contained
   in S by growth and disjointness. Substitute recursively, strictly
   decreasing arrival times. Thus we only ever need upper comparison
   links for W and lower links for its complement.
2. **Only K distinct later times in S.** At any later time j ≥ t,
   the reached labels in S are the intersection of S with the flat
   spanned by Eⱼ(U), for the current region U containing S. Therefore
   each distinct subsequent time on S increases the rank of its
   reached portion by at least one. Initially it contains Eₜ(S).
   This proves the count, even when the new information arrived
   outside S and many labels were reached at once.

In particular the two facts do not require that the reached labels
form a flat globally. Disjoint regions may be very dependent.

## A comparison lemma for the hidden times

Here are details of why the existing tree algorithm applies. For
a group A let q(A) be its (K+1)-st largest distinct p value, using
zero if there are too few. It increases weakly under inclusion.
For a needed comparison b in W ∩ Eₜ(S) against y we have

    w(b) = p(b) ≤ p(y) < w(y),       q(S) ≤ p(y).

Use the [two searches on a path](PREFIX_UNIONS.md#two-kinds-of-price-search).
Recall that paths join equal binary size scales. A path has hanging
child groups. The bottom-up search concatenates their d lists,
omitting the path child. It handles rows that take the path child
and all bottom rows. A separate search on the hanging groups of
each nonbottom node handles rows there missing the path child.
Every witness row is thus a union of prefixes in the search handling
it. Use that search even if b and y are in the same input group.

For a group U let T be the union through U on **its own list**.
In the bottom-up search this means the entire prefix of the
concatenated list, including its portions at lower nodes.
Whenever U participates in a comparison for S we have U ⊆ T ⊆ S.
Use the two pack partitions and charges of
[the rank-slack procedure](RANK_SLACK.md#one-cut-for-both-kinds-of-endpoint).

* Upper packs carry W. Only K members of W in a merge can exceed
  its cut since their times are distinct. Remove those and the
  straddling pack at each large merge. A surviving large upper key
  forecasts q(T), a singleton b forecasts max(p(b),q(T)).
* Lower packs protect the at most K+1 local times at or above the
  merge cut, removing a straddling pack for each. Along y's route
  to this search every merge lies within its input group, hence
  within S. The lower key stays above p(y). Forecast the largest
  demanded p(y) on that key in this search.

These removals are charges in the proof. The two roles cannot clash,
and the upper forecast is at most the lower one on each demand.
Colour an active key by its list and the number of distinct times
in T above its forecast. There are at most d(K+1) colours. Within
one colour the cuts are nondecreasing along its list, since each
positive forecast is a time realised in its prefix. A strict drop
would put the earlier value itself among the later count, in
addition to every value already counted.

Thus the [record count and band accounting](RANK_SLACK.md#why-the-forecast-descriptions-stay-short)
apply with O(log₂(2+d(K+1))) bits per key. Each input group enters
at most two searches. The small subtrees sorted outright are disjoint.
The extra searches change the charge by only a constant factor.
Since K=dk, this proves the stated comparison budget. For ordinary
nodes only, use one list and just the full rows. Leaf rows can only
witness loops when there are no outside predecessors. Unary nodes
can be suppressed by retaining their full row at the child.

There is now a single set Z of at most δm charged endpoints outside
which all required comparisons hold in Q. Contract Z in Q, keeping
its labels as loops. The witnesses in W force every early-reached y
to lose. Contracted winners form a subset of the original Q winners
of size smaller by r(Z), so at most r(Z) ≤ δm such y were promoted.

## Bringing in already known predecessors

Each active region S may carry a set Dₜ(S) of additional labels.
Require these sets to persist by inclusion along growth and mergers.
Replace the early set in the span test by Dₜ(S) ∪ Eₜ(S), and charge

    r(Dₜ(S) ∪ S) − r(Dₜ(S) ∪ Eₜ(S)) ≤ K.

At the first early reach of y require all of Dₜ(S) to be certified
cheaper than y by the preparation. This condition concerns only the
actual witnesses. A stronger convenient rule is to use predecessors
known cheaper than every still unarrived member of S. For singleton
witnesses all comparisons are already supplied by the preparation.

The same conclusion holds. Substituting earlier proofs now leaves
Dₜ(S) as additional premises, since old premises persist. Count
later times by holding **the original Dₜ(S) fixed**. At future j
every label reached so far in S and all these premises are spanned
by the current evidence in the containing region. A label still
unreached is independent over them. Thus each new time increases
rank above the fixed premises, giving the displayed budget. No
new comparisons against these premises are charged to the tree.
For this version assume the region schedule and rank bound directly.

## A test for the general conjecture

Under a known prior let a_y be the initial probability of membership.
A preparation costing O(m) comparisons may choose the layout, and
even the active sets and premises may be chosen in hindsight subject
to the conditions above. Write D for the early-reached labels. For
fixed K,d, if

    E Σ_{y in D} a_y ≥ ηm

for constant η > 0, run the algorithm with δ=η/2. Given the whole
transcript draw an independent posterior order Q. Transfer bounds
the same sum with posterior marginals by δm in expectation. By
Cauchy–Schwarz the expected squared marginal movement is at least
η²m/4. This is a constant [learning rate](../prediction/POSTERIOR.md).
Consequently a hard sequence must defeat this test on every scale,
also in the dual. Indeed reversing the order and dualising
complements every membership bit, preserving variance and squared
marginal movements. Every comparison can be simulated at equal cost.
We have not shown such a region exists in general.

[LocalTimes.lean](../../LinearMatroid/LocalTimes.lean) proves the local flat
property, the distinct-time rank bill with fixed premises, removal of
earlier losses, and the final promotion inequality under support
certificates. It assumes the first-time equivalence and growth rules.
The construction of the searches and the probabilistic implication
are written proofs. Run `python3 -B scripts/check_local_times.py` for two batches of 500
seeded binary cases testing prefix unions, spans and distinct times
with and without growing outside premises.
