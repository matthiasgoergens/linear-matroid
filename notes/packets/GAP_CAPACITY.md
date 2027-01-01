# How many distinct keys can replace the winners in a gap?

[Projecting the gaps](GAP_PROJECTION.md) certifies incoming winners and charges the remaining uncertainty to repeated nominations.

There is a cheaper alternative to reserving Θ(b) markers per block
in [whole-key sampling](KEY_DONORS.md). It gives a one-sided
bound on **every** regrouping. On the other side we identify a
rank parameter which suffices to get the same improvement. The
difference between the two sides is real even for a uniform matroid.

## At one node

Keep the setting of [paired delay](PAIRED_DELAY.md) with n labels
of a matroid M, m current keys in a known partial order R, and
b = N/m for an ambient N ≥ n. The original label order P has
the [one-sided cutoff property](KEY_DONORS.md#result) with g
blocks, degree at most d and e errors. As there d ≥ 1 is fixed.
A key can carry arbitrarily many labels. All its labels occur
consecutively in a fixed internal order.

Fix small constants a,δ > 0. In expected O(m log₂(2+b)) comparisons
we can prepare at most a m compulsory keys A with the following
properties. Consider any remaining legal order agreeing with the
actual relative order of A. Let G denote its basis. There is a
**common** reference basis W. Writing k(X) for the set of keys
carrying labels of X, we have simultaneously

    |k(W − G)| ≤ l g' + 2D d e,
    |k(G − W)| ≤ Σ_i cᵢ + 2D d e.                              (1)

Here l = O_{a,d}(log₂(2+b)), D = 2dl+1. We subdivide into g'
pieces with l g' ≤ l g + δm. The cᵢ are local ranks defined
below. We do not need W, the ranks or the order of A to run the
preparation.

### Obtaining short gaps

Subdivide each block arbitrarily into pieces of at most
s = ceil(d b l/δ) labels. There are at most g + dn/s pieces.
The same cutoffs restrict to them. Determine the full local order
in every piece by asking for all prefixes using
[batched selection](../batches/BATCH_SELECTION.md). The total
quota is O(dns). Add the resulting key relations to R, closing
transitively. Call the resulting order R₀.

In each piece list the distinct incident keys in the order just
learned. Request every consecutive window of l keys in each list.
Also request for each key the l latest distinct keys of its weak
R₀-downset if it has at least l members. Learn these last sets
by another batched selection of total quota at most ml. Log those
comparisons, keeping R₀ fixed for the construction.

Choose A meeting every request. There are at most dn+m requests.
Taking keys independently at rate a/2 and adding one for each
missed request gives expected size at most

    a m/2 + (dn+m) exp(−a l/2) ≤ a m

for l = ceil((2/a) ln(2(db+1)/a)), taking 0 < a < 1.
Use exhaustive unweighted search for a set of the promised size.
A **gap** is a maximal run of nonanchor keys in a piece. Every
gap has fewer than l distinct keys. Every weak downset has fewer
than l keys strictly later than its latest anchor, counting the
whole downset if no anchor is present. The second assertion holds
on all completions since the last-set queries were logged.

### The common scan

Use the early placement on A under R₀. Each anchor label has
its true position. Each nonanchor key takes the gap just after
the last label of its latest anchor predecessor, or zero if none.
Use even true positions and odd gaps. Break ties by a public
topological key order and the internal label orders. The resulting
scan extends R₀, hence P, and is common once A's order is fixed.
It need not respect comparisons learned after R₀ was frozen.
Its clocks t satisfy t ≤ w for every order w under consideration.

Each label y has fewer than l keys of weak P-predecessors z with
w(z) > t(y), by the downset requests. Indeed each predecessor key
is a weak R₀-predecessor of y's key. Anchor labels cannot belong
to W − G by diminishing returns. For two unanchored labels x,y
in strictly successive or more widely separated gaps of a piece,
w(x) < t(y) because an intervening anchor separates them.

## Charge any subset of the losses

Take **any** X ⊆ W − G. Write hᵢ(X) for the maximum number of
labels of X in a single gap of piece i, zero for no gaps. Then

    |X| ≤ Σ_i hᵢ(X) + 2D d e.                                  (2)

In each piece serve requests from X with distinct donors from X
in later gaps. The queue length after each gap is the larger of
its previous length and the number of X labels in that gap.
Discard targets missing a donor in any incident piece. The
[whole-key veto argument](KEY_DONORS.md#sample-keys-then-veto-individual-labels)
applies verbatim to the rest. In detail, each target forbids the
fewer than dl keys threatening its donors, excluding its own since
no donor clock lies strictly inside a nonanchor key. Mark keys
independently at rate 1/D, keeping targets with marked key and
no marked forbidden key. At least a 1/(2D) fraction survive in
expectation. Raise the survivors to real prices and propagate on
P. Their donors stay put and win, while the targets lose before
them. The cutoff errors pay for at most d e survivors on each
marking. This proves (2).

Taking one label per key of W − G gives the first half of (1).
With zero errors one can even localise all possible losses to
the last gap containing an unanchored W winner in each piece.
Indeed a target outside all these gaps has a later donor in every
incident piece. Raising just that target gives a contradiction.

## The other side via contraction

For a gap let Q be its labels in W. Define its capacity by

    max_Y  r((W − Q) ∪ Y) − |W − Q|,

where Y ranges over subsets of the complement of W with at most
one label per key. Let cᵢ be the maximum capacity of any gap
in piece i, or zero. These ranks can be far below |Q|. For
example if the only outsiders able to replace a hundred labels
in Q all belong to the same key, the capacity is at most one.

Choose one label per key of G − W to make Y. Start with
(W ∩ G) ∪ Y, independent since contained in G, then scan W − G
in any fixed order. This extends to a basis since W spans.
Write X for the skipped labels of W − G. We have |X| = |Y|.
The **same X** satisfies for every gap

    |X ∩ Q| ≤ r((W − Q) ∪ Y) − |W − Q|.

Indeed the new basis with its Q labels removed has exactly
|W − Q| + |X ∩ Q| elements and is contained in (W − Q) ∪ Y.
Equivalently, scanning the gap last can only increase its skips.
Apply (2) to X to prove the second half of (1). Matching each
lost label separately to some exchange partner would miss the
simultaneous rank constraint.

## Consequence for exact optimisation

Suppose the preparations above on all required nodes have

    Σ_i cᵢ ≤ κ l g'

for a fixed κ ≥ 1. For example it suffices that in each piece
the winners carried by a single nonanchor key have capacity
at most κ, defined by the same contraction formula. Indeed split
a gap into these groups. For fixed Y the rank gain on removing
the entire gap is at most the sum of the gains on removing the
groups individually, by submodularity and independence of W.
One may impose the condition for every possible reference scan,
or bound its expectation. This is a condition on the regroupings,
not an assertion that bounded multiplicity persists automatically.

For each fixed η > 0 the resulting bound is

    O_{d,κ,η}(n + (g+e) H^(1+η)),       H = 1 + log* n.

Use this expression inside the O as N. As in [paired delay](PAIRED_DELAY.md#3-a-sufficient-condition-without-an-anchor-sorting-bill),
take σ = min(1/20,η/20), 3λ^σ ≤ 1/2, ρ = λ/4 and a = λ/4.
Stop at b ≥ H^(1+2σ) using the generic grouped solver. Below
that scale (g+e) log₂(2+b) = o(m) for large H. Choose δ small
in terms of κ,ρ,λ. By (1), any two orders agreeing on A differ
on at most 2(l g' + Σ_i cᵢ + 4D d e) keys through W. This is
at most ρλm/4, in expectation if needed. Both placements of the
fresh paired sample are such orders. Its disagreement statistic
counts keys, so this bound suffices with no label diameter bound.
Bounded H is covered by the generic solver.

### Why short gaps alone do not finish the argument

Take rank r uniform on 2r labels. One key carries r labels and
there are r singleton keys. Use two blocks, the large key alone
and the singletons in a known chain. Every greedy answer is a
prefix in each block. Leave the large key incomparable with the
chain and put anchors every l positions on the chain, starting
at position l, and also anchor the last singleton. This meets
all the requests for l ≥ 2. The comparisons within each piece
and the downset requests can all be answered from the chain.
In the early scan break zero ties with the large key first. In
the actual order put it last. W loses one key and G gains r keys.
The one-key gap has capacity r. Even after adding a fresh sample,
when the large key is missed the late and early answers disagree
on all sampled singletons. Every singleton has a late supplier
while the large key goes to the final bucket.

A single extra compulsory key fixes this example. The question
is whether high-capacity gaps can always be handled cheaply by
choosing the anchors or the comparisons more carefully.

## Checks

[GapCapacity.lean](../../LinearMatroid/GapCapacity.lean) proves
the total skip identity and simultaneous contraction inequality
under the independence and spanning rank identities.
[KeyDonors.lean](../../LinearMatroid/KeyDonors.lean) gives the veto
bound. The preparation, choice of representatives, queue assembly
and asymptotics above are written proofs.
[Small binary checks](../../scripts/check_gap_capacity.py) tested
5,411 differing scans and all 35,212 subsets of their old-only
winners. On 13,752 the contraction gain for the chosen Y was
strictly smaller than the subset size. This last count concerns
the chosen Y, not the maximum over Y.
