# One visible obstruction per round

[Looking back one probe](BACKWARD_PROBE.md) removes the transitive change charge when pairs that rarely separate have bounded degree.

The [paired search](PAIRED_PROBE.md) can reuse comparisons chosen by
the search itself **without paying for the identities of those
comparisons**. The price below counts how often a key acquires new
public predecessors. It can be linear even if the auxiliary comparison
graph has entropy Θ(n log n).

There is a second saving. In each failed scan it suffices that
**some** obstructing original dependency crosses a hidden cut.
The dependency can change from round to round. We never send its
identity to a decoder. Even if the two keys named by the scan have
the same colour, a third key can predict a reply.

## Statement

Use the deterministic [paired algorithm](PAIRED_PROBE.md#the-algorithm)
with m = ceil(12h) + 1, h ≥ 1. There are n keys in random strict
order Π under a known prior. A deterministic client requests greedy
increments of submodular functions based on preceding answers.
Let T describe the conversation, and D the union of its true need
relations. For one matroid D is the fundamental exchange graph at the
minimum basis and H(T) ≤ n bits.

Before each scan a deterministic auxiliary routine may read all
previous probes, make extra comparisons, and choose a certified
strict partial order P. Require P to grow by inclusion. The raw
intervals are used separately as before. Let L be the expected
number of extra comparisons. Between consecutive failed scans count
one change for each key whose strict P-predecessor set grows,
regardless of how many predecessors arrive together. Let K be the
expected total. The first P is free in this count.

Draw a hidden red-blue colouring C with sides A,B conditionally on
Π. Put J = I(Π_A ; Π_B | C). In the analysis keep just the arcs
of D crossing C, calling the resulting graph E. At each failed scan
form the current graph

    R = (E ∪ E P) ∖ P.

Call this round covered if at least one of the following holds with
the notation of the [scan](POSET_CUT.md#the-modified-scan).

1. An arc i → y of R has tᵢ ≥ lᵧ.
2. An arc y → i of R has tᵢ ≤ uᵧ.
3. R contains y → x.

Here t denotes actual position, l,u the propagated slots and x,y
the two named keys. If the expected numbers of rounds and covered
rounds are F and W, suppose

    F ≤ b + h W.

**Theorem.** The expected number of comparisons is

    O(h (b + h(n + K) + H(T) + J + L)).

All structural work is free. The algorithm sees neither C nor the
obstructions. In particular take constant h and linear b,K,L,J to
obtain linear comparisons for a single matroid under the prior.

One way to meet coverage is to exhibit an obstruction for the
unfiltered D at each round except b in expectation. Each arc in
that obstruction comes from i D k, possibly followed by k P j.
Only i and k need to separate with conditional probability at least
1/h. The scan lemma always gives an unfiltered obstruction.
Alternatively one may choose the obstruction **after** seeing C,
as long as the expected count W suffices.

For example, colour the groups of a hidden partition independently
and fairly. A round with even one obstruction from a between-group
dependency is covered with probability at least 1/2. Public
comparisons may go between groups. There is no requirement to
identify the partition or to sort individual groups. If the
partition is Z then J ≤ I(Π ; Z) + I(Π_A ; Π_B | Z,C) by the
chain rule and conditional independence of the coins. The test for
a single matroid now concerns the actual probes on that instance.
No estimates on recursive minors are needed.

## Two directions age differently

Fix an execution and C. A key has an outgoing side (upper endpoint)
and an incoming side (lower endpoint). At the end of each probe of
that key, freeze any still unfrozen side for which the raw interval
contains no current R-neighbour in that direction. Save its endpoint.
A promoted point freezes both sides. On an incoming change discard
the lower freeze and its target for the affected nonpoint, starting
a fresh incoming side. Points stay fixed forever. There are at most
2n plus the realised change count many sides over the whole run.

**An upper freeze never needs resetting.** Write P ⊆ Q for the
old and current public orders. Each current arc i → j has a witness
i E k with k = j or k Q j. Since i Q j is false, i Q k is false
by transitivity. Thus i → k was already present in the old graph.
The saved upper boundary was at most tₖ ≤ tⱼ. This handles even
a large number of new derived successors at once.

An incoming arc i → j absent before must use a new predecessor
k of j. Indeed an old witness would suffice since i Q j is false.
So during a lower freeze's lifetime the incoming set only shrinks.
Its saved boundary remains at least the position of every current
predecessor. One can reset only on actual growth of the incoming
R-column, allowing simultaneous deletions. The decoder can see
this smaller change count from T,C and public history.

## Assign a boundary once per side

When an upper side freezes, give it the minimum saved lower
boundary among current successors with a frozen lower side.
When a lower side freezes, give it the maximum saved upper
boundary among current predecessors with a frozen upper side.
Omit empty targets. Keep each target until its own side resets,
even if its supporting arc disappears. The inequalities just
proved ensure every target is valid. For a nonpoint the relevant
inequality is strict because the target is a chain member. A point
automatically satisfies its targets.

Consider a covered round at the start of the probes. In cases 1
and 2 the relevant side of y cannot be frozen. In case 3 the raw
intervals do not yet force y before x. If the upper side of y
and lower side of x are both frozen, the later freeze saw the arc.
Indeed the arc has been present since the current lower freeze,
since otherwise its arrival would have reset that side. If x is
a point whose lower side was never reset, a new arc can instead
arrive after both freezes. In that case the persistent upper
boundary of y is already at most the point x, contradicting
overlap. The same separation holds if y is a point and x has
a valid lower freeze.

Thus for two nonpoints the later freeze saw the other current
freeze. Its target remains pending, since satisfying it would
separate the intervals. In all cases choose one probed side that
is unfrozen or owes a boundary. The other key's probe cannot
change that status before the chosen probe. P stays fixed within
the round.

Charge a first freeze or a discharge once per side. If neither
occurs, the chosen search is light. Either it still contains a
current neighbour in its direction, or its pending chain target
is strictly inside the reported interval. This accounts for
every covered round with at most 4n plus twice the realised
change count in one-time charges.

## Predict replies without naming the obstruction

Give both private records C,T, the two linear-size chain insertion
tapes from [the tape argument](ADAPTIVE_CUT.md#paying-for-a-light-reply),
and **two bits per search** marking which sides froze. Encode
the tape length separately as described below. Each record additionally has its
own colour's suborder. At every public prefix the records can
reconstruct all past P, the graphs R, resets, freezes and targets
so far. Future comparison identities are unnecessary.

For a search on a fixed key the opposite record guesses at most
two light groups, one per side. Use the pending boundary for a
frozen side. On an unfrozen side the following public-history
rules use only the opposite suborder, T and C.

* **Outgoing.** Take the earliest direct E-successor still
  incomparable in P. If any current successor lies inside, the
  direct witness k from the persistence proof is also inside.
  All these candidates have opposite colour.
* **Incoming.** For each current incoming arc i → j take i if
  opposite to j. Otherwise take a middle key k with i E k P j.
  Such a key exists because the direct edges cross. It is opposite
  to j and lies strictly between i and j. Select the latest of
  the resulting candidates. If any incoming neighbour was inside,
  this candidate is inside too.

The tapes locate these candidates among the current points. For
a chain member use its preceding gap. A strictly interior point
has both incident gaps in the group. Thus every charge beyond
the one-time allowance gives a correct light guess. No table
of pointers for successive graphs was used.

## Information account

Let V ≤ 2F be the expected number of searches and Z the expected
number of counted correct guesses, one per covered round beyond
the one-time allowance. Then

    F ≤ b + h (4n + 2K + Z).

On each supported input every search promotes a key or passes
a fresh chain member, so the bit tape length is at most
2n(n+1). A fixed-width length field uses O(log(n+2)) bits.
The initial mutual information of the records is at most
J + H(T) + O(n) + 2V. Auxiliary comparisons can increase it by
at most L in expectation. Public choices based on previous
replies cost nothing further.

At each probe the side owning the key knows the reply from its
order and the tapes. Thus the information drop is the mutual
information of reply and opposite record at that public history,
as in [paired probing](PAIRED_PROBE.md#bound-with-a-cut-chosen-in-hindsight).
Under independent draws of the two, the light guesses succeed
with probability at most 2^(1−m). Binary relative entropy and
telescoping therefore give

    12h Z ≤ (m−1) Z ≤ J + H(T) + O(n) + L + 3V.

Substitution absorbs half of V and proves the claim.

## Scope of the saving

Adding a disjoint matching of adaptive comparisons costs at most
one incoming change per pair, irrespective of how much previous
search history was used to choose the matching. More generally
the final number of comparable pairs bounds the changes. A single
comparison between the tops and bottoms of two existing chains can
affect many columns by transitivity, so K ≤ L is not automatic.

Why avoid the graph entropy even though the graph is a function
of the run? Its entropy can be bounded by the entropy of all probe
replies and auxiliary bits, but substituting that bound would put
the very quantity we need to bound on the right with no saving.
The change count instead admits independent combinatorial estimates.

The main open step is to choose auxiliary comparisons cheaply while
keeping enough covered rounds. For a hidden matching it would help
to show that rounds obstructed solely by partners either reveal
those partners or permit a different scan.

[Lean](../../LinearMatroid/MovingCut.lean) checks persistence,
the new-predecessor implication, the overlap inequality, the
opposite-colour middle key, survival of an original dependency
and budget absorption (use h n and h K for the scaled counts).
The scan execution and information argument remain written proofs.
