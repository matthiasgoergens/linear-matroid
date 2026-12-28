# Count changes of direction across many bases

The [date packing test](../prices/DATE_FRONTIER.md) asks for long paths
in the fundamental graph of the unknown optimum. We can make this
test harder to satisfy. **Switch freely between many bases and count
an entire directed path as one step.** Only the endpoints of that
step need to be described. On a fan this can replace a path through
every rim edge by one step.

The bases can come from different orders consistent with the final
comparisons. We use the [variation estimate](CUT_REPLAY.md) but
dispense with the score LP and with reconstructing the partition.
The only unknown dates we have to recover are those of selected
failed forecasts.

## A preorder from counts

Fix a node, the actual local optimum G and the
[hidden closing blocks](FLOOD.md#1-the-hidden-plan). Give terminal
vertices one common last block number. Each block prefix A is
tight at G, meaning |G ∩ A| = r(A), since no exchange enters it.
A basis respecting the plan means one tight on every such prefix.
Equivalently it is a union of bases of the block projections at G.
Indeed the G elements in preceding blocks span those blocks, so
contracting either set gives the same ranks on the next block.
Keep all triggers when forming these projections.

Take t respecting bases J₁,…,Jₜ and give the decoder only the
multiplicities z(x) = ∑ᵢ 1[x ∈ Jᵢ], in addition to G. Keep all sets A
satisfying

    |G ∩ A| = r(A),       z(A) = t r(A).

Write x ≼ y if every kept set containing y contains x. This preorder
can be computed by unweighted enumeration. As every true prefix is
kept, x ≼ y implies that x's block is no later than y's.

**Exact description.** The preorder is the reflexive transitive
closure of the union of fundamental graphs at G and all Jᵢ, each
directed from its own winners to outsiders. Indeed each term in
z(A) is at most r(A), so equality forces all t equalities. For one
basis, tightness is equivalent to closure under predecessors by
fundamental circuits. Thus all kept sets are precisely the ideals
of the union. If x cannot reach y, the ancestors of y including y
witness failure of the implication.

This also recovers the implications of every other decomposition
of z. Even the undirected graph of comparable pairs can be much
denser than the union of the given graphs.

**Optional strengthening.** Keep only sets that occur as a prefix
of a possible plan under the pilot history, G and header, with every
prefix passing the two tests. One can include the counts in each
block of L public subsets chosen from those data, L = ceil(log₂ m)
at size m. These counts cost O(m/L) bits per node since there are
at most m/L³ closed blocks. The true plan still qualifies. Deleting
sets only adds implications. The exact graph description above
refers to the original test.

## A fan example

Use spokes b₁,…,bₖ as G and rim edges eᵢ between consecutive spokes.
Take a single block and the other tree J consisting of bₖ and the
entire rim. The G graph is the alternating path. At J one can
exchange eᵢ for bᵢ since removing eᵢ disconnects the first i rim
vertices from the hub. Hence

    eₖ₋₁ → bₖ₋₁ → eₖ₋₂ → bₖ₋₂ → … → e₁.

The two extreme rim edges are 2k−4 edges apart at G and comparable
after adding J. A single block illustrates the metric only. It gives
no lower bound for decoding the dates.

## The stronger obstruction

Run precisely the [two sequential passes](../prices/DATE_FRONTIER.md#a-packing-obstruction-for-arbitrary-matroids)
and final weighted probes of the date packing test. Write
H = 1 + log* n, c = ceil(log₂(16H)), d = 2^16 and K = 2^(dc).
Use the same large cutoff, increasing it for the optional counts.
All counts in the following accounting are expectations across the
prediction traversal. Its comparison cost remains O(n H c).

* D counts ordinary nonanchor closed outsiders whose final interval
  straddles their trigger date. These are the residuals.
* R counts unresolved true final forecasts, T geometric exceptions
  and public skips, J the number of changed G bits on descent.
* W counts the absolute changes of z along the public paths of
  surviving labels, starting from zero. A disappearing label costs
  nothing. Take t fixed publicly for the experiment.

For any choice of respecting bases with W ≤ 4096 D, form the preorder
at each node. Choices may depend on the entire run. Inside each closed
block use the undirected graph joining distinct **comparable** pairs.
It is connected since it contains the original internal edges. For
each residual choose a shortest path to its trigger, retaining at most
its first d steps as an arm.

Pack residuals at a node in groups of K, never reusing a root.
Within a group require all of the following.

1. Arms have d steps and avoid their trigger. Their roots have
   distinct dates and their pilot bins straddle a common integer.
2. Arms are disjoint and **no vertex of one is comparable with any
   vertex of another**. This excludes paths using vertices outside
   the arms, including paths that change basis at each step.
3. Each pair of roots can have either strict date order on alternative
   plans consistent with the pilot, G, header, optional counts and
   prefix tests. Require both arms internal to their respective
   closed blocks, with ordinary closed outsider roots whose pilot
   bins straddle their own dates. Alternatives can vary by pair.

For any maximal packing let P be the expected number of unpacked
roots. If the repair test fails, 2^16(R+T) > n, then

    D > 2^14 n,       128 P < D.

In particular we can choose the profiles and paths to try to spoil
the packing. The test applies even to **any 2^24 global completions**
of the final transcript, with repetition, chosen after the run.
For each completion take at every node its optimum on the hidden
product of projections as one Jᵢ. By [the two variation bounds](CUT_REPLAY.md#test-by-optimising-inside-the-true-blocks)
each mask costs at most n + 6(R+T) in expected changes. Triangle
inequality gives W ≤ 2^24(n + 6(R+T)), within budget on failure by
the inequalities below. No completion is supplied to the algorithm.

## Encoding only the turns

Send the unpacked mask and orient each retained step on an unpacked
arm in a direction certified by ≼. Give the two endpoint multiplicity
lists, counting tails and heads separately. Reconstruct **all**
realisable edges with these lists in the preorder. Each is internal.
Indeed the sum of head minus tail block numbers is determined by the
lists, zero on the selected edges and nonnegative term by term in
every realisation. If x ≼ y ≼ z and a reconstructed edge joins x
to z, y is in their block too. Thus no intermediate vertex of a
long directed path has to be named.

Enumerate possible plans as in the optional test, also requiring
all reconstructed edges internal and unpacked roots ordinary closed
outsiders straddling their pilot dates. Here straddling means that
the pilot bin straddles the block's date. The true plan qualifies.
Use the weak date order forced on unpacked roots over these plans.
Put aside roots with determined dates. In an antichain of the rest
take representatives of distinct dates. Every representative's arm
avoids its trigger, or its date would be known. A comparability or
intersection between two arms would force a date inequality. The
pilot cut intervals intersect pairwise and hence have a common
integer. Incomparability supplies both alternative orders. Thus K
representatives would violate maximality.

The [live-group code](../prices/DATE_FRONTIER.md#a-coding-lemma-for-weakly-ordered-data)
now costs at most dc+1 bits per unpacked root plus the histogram.
It recovers each required date before the second pass. Force the
unique second bin cut by that date. Its public conditional probability
is at most 2^(−2^20 c). The decoder receives no future comparisons.

## Charges

Use the two likelihood accounts of [date packing](../prices/DATE_FRONTIER.md#paying-for-the-information).
Add two geometric counts per visited label for positive and negative
changes of z, mass (1−p)p^j at j with p = 2^(−c). Cap j at t.
This costs cW plus at most 4p times the nonleaf volume in defaults.
The two endpoint lists replace the previous single degree list,
adding at most 2p per visit in defaults. The volume is at most 4Hn,
so the extra defaults cost at most 2n. Optional counts sum to at
most n bits by geometric decrease of L along surviving paths above
a large cutoff. The histogram remains unchanged. The two lists cost
at most 2dc per unpacked root in nonzero charges. Thus

    2^20 P ≤ 16n + J + W + (3d+6)P,
    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

The second account is unchanged. It implies D > 2^14 n on failure
and hence 2^24(n+6(R+T)) ≤ 4096 D. The first inequality now gives
128 P < D under the stated variation budget. In particular the
estimate uses expected counts throughout, without conditioning
on whether a single run failed.

Excluding this strengthened packing on the relevant record priors
suffices for exact O(n H c) expected comparisons by the same
[repair argument](POSTERIOR_FLOOD.md#4-why-a-single-traversal-suffices-on-a-record).
We have no exclusion for arbitrary matroids. Long paths in a
comparability graph need not themselves be induced paths in the
original fundamental graph. The original fan-minor test remains
available separately by using only G.

## Checks

[TurnReplay.lean](../../LinearMatroid/TurnReplay.lean) checks the
aggregate tightness deduction, preorder implications, recovery
including intermediate vertices under arbitrary endpoint re-pairing,
and both budget calculations. The graph characterisation, coding
and application to the algorithm are written proofs.

Run `python3 -B scripts/check_turn_replay.py`. On all binary [I₃ | A]
presentations it checks 27,344 two-basis pools. In 5,418 the joint
closure implies a pair missing from both separate closures with G.
In 19,299 the endpoint lists tested admit further pairings. The
128-spoke fan check compresses distance 252 to one step. These
tests concern the decoder, independent of the distributional claim.
