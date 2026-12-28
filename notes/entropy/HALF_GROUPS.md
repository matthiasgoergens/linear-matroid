# Independent on half of each group is enough

This answers the challenge in section 6 of
[Claude's handoff](https://github.com/matthiasgoergens/linear-matroid/blob/3015b87/FOR_CODEX.md)
on the wild-labels branch.

**Theorem (written proof).** Fix a matroid on n labels with atomless
real priorities, almost surely distinct. Partition the labels into
independent groups of arbitrary sizes. Within each group of w labels
assume that every subset of at most floor(w/2) labels has independent
priorities. Then there is a deterministic comparison tree correct on
every strict order with expected O(n) comparisons. The constant is
independent of the group sizes and of the matroid. Marginals may all
be different. Structural computation is free.

There is now also a short proof by [sparse projections](SPARSE_PROJECTIONS.md).
Sample one uniform label in each group smaller than 16 and a uniform
floor(w/2)-subset otherwise, independently across groups and of the
input. Exempt the internal pairs of small groups. Each other pair
survives with probability at least 1/225 by multiplying inclusion
probabilities across groups or using sampling without replacement
within a large group. Conditional on the subset the keys are independent,
so D = 0. The exempt graph has degree at most 14.

The direct proof below uses a deterministic witness assignment.
The important observation is that we can describe **one threshold
label per charge** without spending log n bits per charge. After
that we only need to read those particular keys and some anchors.
We never condition on all other keys in the target's group.

## 1. Reserve a few keys per group

First suppose every w is at least 16. Use the deterministic algorithm
of [independent priorities](PRODUCT_EXACT.md), sections 1–3, with
m₁ = 2⁴⁸, mⱼ₊₁ = Rmⱼ with R = 2¹⁶. As there, stop and sort the active set before
the first stage with m ≥ log₂ n. For each earlier stage set
d = 2^(−m), M = d^(−10), q = d^(−4).

Make the witness assignment for **all** stages at once. Give each
completed elementary interval q distinct witnesses of marginal mass
at least d in it, using each label at most once in the entire run.
In every group use at most floor(w/16) labels in total.

Indeed, send q/M units to each of M eligible labels per interval.
At any one stage a label is eligible at most 1/d times, so its
total load over all stages is at most Σ d⁵ < 1/32. The load in a
group is at most w/32 ≤ floor(w/16). Integral flow gives the desired
assignment in the network from intervals to labels to groups to the
sink, with unit capacity per label. All choices are made before
reading any comparisons.

Consequently **all witness keys are jointly independent**. In
particular the candidate-anchor concentration, independence of bad
candidate events and discard-both stack estimate of PRODUCT_EXACT
apply unchanged. With probability 1−O(d) every mark of a fixed
label at this stage is good. This is unconditional, including for
a witness. No independence between the mark event and that label
is required. With good marks every possible nonpoint gap for it has
marginal mass at most 4d.

Section 6 treats smaller groups, including mixed sizes.

## 2. A short description of all thresholds

An active label is either a point or has two formal slots in its
reported open gap. Points have their actual positions. Immediately
after each anchor put left slots tied by ID, then actual interior
points in key order, then right slots tied by ID just before the next
anchor. Use all surviving anchors as boundaries, including inactive
ones. A bracket spanning several elementary gaps uses the slots at
its two outer boundaries. This orders positions even for overlapping
brackets. Let L and R be the completions placing each nonpoint at
its left or right slot respectively.

Recall the [charge identity](PRODUCT_EXACT.md#1-certifying-decisions-with-intervals).
In the current minor, a label contributes one L charge if it wins
in L but loses when moved alone to its right slot. An R charge is
the analogous flip from loser to winner when moved left in R.
The total charge count equals the number left active. Points pay
zero. Irrevocable decisions use predecessor inclusion, so correctness
is independent of the input distribution.

At each completion record its basis. At L, for **every basis member**
record the earliest exchangeable outsider if any. At R, for **every
outsider** record the latest exchangeable basis member if any. For
a charged label its recorded neighbour is precisely the threshold
between its two slots. For instance at R the fundamental circuit
spans the outsider as soon as its last other member arrives. Before
then the preceding basis members do not span it, and they span the
whole preceding prefix with that outsider omitted. At L use the
reversed dual. Loops and coloops cannot be charged.

For a fixed family of at most s nonempty sets on s labels, **the
vector of all minima is determined by its multiplicities**. Suppose
two assignments have the same counts. Sum the ranks in the first
order of the two sets of answers, with multiplicity. In each row the
first answer has rank at most the second, strictly less if they
differ. But the sums agree. Maxima follow by reversal. Hence encode
the counts in unary with terminators, at most 2s bits. The decoder
knows all the sets from the basis and matroid, omits empty sets,
and can enumerate orders for free. Neither the algorithm nor the
encoder has to find a comparison-efficient way to do this enumeration.

## 3. Choose targets so a product estimate is valid

Weight each charge by its stage m. Exclude charges with a failed
mark or with a target that is a witness at this or **any later**
stage. Their total weight B has E B = O(n). Indeed the first cost
is O(n Σ m d). At most nd⁵ labels are witnesses at scale m, and
each such label has at most two charges per earlier or equal scale,
of total weight below 3m.

Let W be the remaining weight. Select the last remaining charge
per label, breaking ties arbitrarily. This retains at least W/3.
Each chosen label i points to the threshold label y(i) from its
chosen charge. In each group keep the heaviest floor(w/16) chosen
labels, or all if fewer. This retains at least 1/32 of the weight.

Colour groups independently red or blue. Keep an arrow if its
source group is red and its destination is either in the same group
or in a blue group. Independently mark each label head or tail
with equal probability. Keep only arrows from a tail to a head.
Each arrow survives with probability at least 1/16 since i ≠ y(i).
Fix an outcome retaining total weight V ≥ W/1536. These choices
are for analysis and can depend on the actual order.

Mark the selected charges directly at their stage, using two bits
per active label. No colour information is needed.

## 4. Decoding without revealing a group

For each executed stage send the following data in a prefix message.

* Comparison outcomes for sorting the witness sets and running the
  stack, with deterministic comparison paths. Total O(n Σ m d⁵)
  bits. Thus all surviving anchor identities and orders are known.
* For each active ID its fate (fix in, fix out, or continue), point
  status in this batch, two basis bits and two selected-charge bits.
  Send both multiplicity vectors from section 2.

Start from all labels. The fates specify the next active minor,
so parsing needs no stage sizes. Pad the second part to 16s bits
per stage of s active labels. We do not replay the unreported
internal searches, and no posterior depends on them.

Fix a message in the image. Read the numeric keys of all surviving
anchors at all executed stages and all selected threshold labels.
None is a selected source. For thresholds this is the head/tail
rule. A source could not have survived as an earlier anchor because
it was active throughout and active points remain points until
decided. Current and future witnesses were excluded.

In a group containing selected sources, the labels just read consist
of at most floor(w/16) anchors and at most floor(w/16) internal
thresholds. No other group can send a selected arrow into this group.
Adding the sources themselves uses at most 3 floor(w/16) labels.
Thus for this **fixed message**, under the original law the source
keys are independent of one another and of all keys just read.
Other groups may be read in full. We have not conditioned on the
message being generated.

For each selected threshold we can place it relative to the anchors
at that stage. If a point, use its key directly. Otherwise its own
key and its preassigned surviving marks determine the frozen gap,
hence its formal slot. For the source i the threshold position lies
between the two slots of at most one possible search gap, since its
gaps are disjoint. That gap is now known. Reject if missing or of
marginal mass above 4d. A true occurrence of this message requires
every selected source to lie in its specified gap. Consequently

    Pr[message] ≤ ∏ 4·2^(−m) ≤ 2^(−V/2),

where the product ranges over the selected sources. This is an
upper bound obtained by ignoring the remaining message constraints.

## 5. Accounting

Write A = Σ m s over executed stages. The charge identity gives

    A ≤ m₁ n + R(W+B).

The same right side pays for the final sort, up to a constant.
Expected prefix length dominates entropy, hence

    E W / 3072 ≤ E V / 2 ≤ H(message) ≤ O(n) + 16 E A / m₁.

Since 16R/m₁ < 1/3072 this absorbs the W term, giving E A = O(n).
Stage costs are O(m(s+nd⁵)) as before. This proves the claim when
every group is large.

## 6. Mixing small groups with large ones

Here are the changes for the full statement. Small groups (size
below 16) can in fact have arbitrary internal dependence. Use one
witness slot per small group over the entire run. The same flow
works since w/32 < 1 for such a group. The witnesses remain jointly
independent. Sort within small groups up front. Treat each small
group as a certificate block, each member of a large group as its
own singleton block. Use [block certificates](BLOCK_ANCHORS.md#1-certify-by-moving-a-block-together)
in place of individual certificates, tightening brackets only within
each certificate block. Forget point status between stages. Thus
no old point chain has to be merged. The same rank cancellation
and costs hold. The original witness and mark construction is
unchanged. Every promoted point lies between anchors of consecutive
indices, with at most 2M promotions in that gap.

The earlier version of this section used hidden anchors before
they were available, as [Claude's audit](https://github.com/matthiasgoergens/linear-matroid/blob/1afec80/FOR_CODEX.md)
pointed out. We now use one message for all groups and decode
in reverse stage order.

**Choose arrows.** Use the exclusions of section 3. For a small
group exclude a charge if any member of the group is a witness now
or later. This increases the expected exceptional cost by at most
a factor 15. Keep the last remaining charge per label, then the
heaviest floor(w/16) such charges per large group and the heaviest
one per small group, or all if fewer. The two steps keep at least
1/3 and 1/32 of the weight respectively.

For each charge in a certificate block C, let P be the earlier
active members of C in the known internal order. In the indicated
completion take two scans on the outside, contracting P and then
P plus the source, deleting the other members of C. By the
[interface lemma](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels)
the unique lost label is the threshold between the source's tightened
slots. It lies outside C. Use this threshold for the colouring rule
of section 3. As there, we retain V ≥ W/1536. In particular a
selected source in a small group can only point to a blue group,
and **no** selected arrow can enter its own small group. In a large
group with selected sources only internal arrows can enter.

**Describe the arrows.** Send the internal orders of small groups
and the colours and head/tail marks in O(n) bits. Use section 4's
message with the two multiplicity vectors replaced by the following
four tables, two per orientation, one per scan type. Each table has
one row for each selected source at that orientation and stage.
Its minor is known from the source, block and internal order. Encode
the changes relative to the full completion basis by [aggregate
addition and removal counts](SPARSE_PROJECTIONS.md#1-compress-the-changes-to-a-basis).
These determine every row simultaneously, hence every threshold ID.
At most s rows per table change at most 30 labels each, so unary
counts with terminators cost at most 32s bits per table. Pad the
whole per-stage record apart from the witness computations to 256s
bits. The fates allow parsing the entire message before reading keys.

**Test in reverse.** Fix a message in the image. In every group
without selected sources expose all keys. In each large group with
selected sources use only the sources, the anchor IDs across all
stages and the internal threshold IDs. As in section 4 there are
at most 3 floor(w/16) such labels. In a small group with a selected
source use its key and at most one witness. These two keys need
not be independent. Hide the entire small group until testing its
single source. No other test needs its keys as threshold keys.

Expose the nonsource keys of the indicated large-group vectors.
Process stages from **last to first**. At stage j every required
anchor is available. Indeed, if an anchor is itself a selected
large-group source, or belongs to a small group with a selected
source, the exclusion rule forces that source's stage to be strictly
later than j. Its test has already finished.

Every selected threshold in a large group is a nonsource by the
head/tail rule. A threshold in a small group belongs to a fully
exposed group, so the decoder can position all its blockmates using
their keys, point flags and surviving marks. Tightening takes place
only within that block. Hence the threshold position identifies
at most one original search gap for the source, because the
tightened slots are inside the raw gap. The decoder never needs
to tighten the source's own slots.

Test the required source intervals of mass at most 4d, then expose
the tested sources and their small groups, if any. For this fixed
message all untested large-group sources are independent of one
another and of the exposed vectors. Each untested small group is
independent of all the others and is tested at just one marginal.
The sent internal orders and witness comparison outcomes are used
as fixed data, never conditioned on. Dropping those constraints and
iterating the interval tests gives probability at most 2^(−V/2).

Thus E W/3072 ≤ O(n) + 256 E A/m₁. Since 3072 · 256 · R < m₁,
the same absorption works. In fact the direct argument only needs
independence of every 3 floor(w/16) keys in each large group.

## Verification scope

[Lean](../../LinearMatroid/HalfGroups.lean) proves that equal multiplicities
force every minimum, checks the group capacity and retained fraction
arithmetic, and verifies absorption for scaled expectations. The
flow construction, probability bound, decoding and comparison tree
remain written proofs. Only expected comparisons under the prescribed
law are bounded. No worst-order linear bound follows.
