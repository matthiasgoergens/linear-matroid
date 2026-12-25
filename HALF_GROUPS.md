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

Split the nonexceptional charge weight into W₁ on large groups and
W₂ on small ones. In the latter case exclude any charge whose
**group** supplies a current or future witness, increasing E B by
at most a factor 15 in the witness term.

For W₁ use the previous message, with small groups treated
as permanently blue and fully read. The source is a singleton
certificate block, so its charge still uses an ordinary basis
exchange. A threshold in a small group can be positioned because
all its blockmates are exposed. Current and future witnesses were excluded. However, an **earlier**
surviving anchor that was active at that time might now be a target.
To avoid reading any such earlier target in advance, proceed in
chronological order. First expose all required nonsource keys.
At each stage read the sources scheduled here only after testing
them against their required intervals. Every current anchor that
is a source has already been read. The restricted vector of anchors,
thresholds and sources is still a product on each red group.
This gives E W₁/3072 ≤ O(n) + 16 E A/m₁.

For W₂ use a second, separate message. Choose one last charge per
small group with such a charge. Its weight covers at least 1/45
of the group's total. At each stage, for the chosen orientation
and group C, let J_C be the difference of the two outside greedy
bases with C deleted and contracted. It has at most 15 members.
Draw arcs to other chosen groups at this stage meeting J_C. Every
induced subgraph has a vertex of undirected degree at most 30,
so 31 colours suffice. Save a heaviest colour at each stage. The
saved weight V₂ is at least W₂/1395.

Use the same message format as before, marking the saved charges.
Also send the small group orders in O(n) bits. We can parse all
stages before reading any numeric keys. Initially expose all groups
except the saved small groups. Before the tests at a stage, the
only hidden groups are those saved now or later.

* Every anchor is exposed, since the hidden groups were excluded
  from current and future witness service.
* For each active member of a group saved **later**, send its raw
  bracket index and, if promoted, its rank among promotions in its
  gap omitting groups saved now. The promotion flag is already in
  the message. These fields cost at most 16m bits per member since
  there are at most 8/d marks and at most 2M promotions in the gap.
  The entire extra cost is at most 240 V₂/(R−1) < V₂/128.
* Exposed placements can be computed from keys and marks. Insert
  the later promotions at their reported ranks. Tightening stays
  within a block, so this recovers both completion orders outside
  the groups saved now, including positions relative to anchors.

For a saved target i in C let P be its earlier active blockmates.
Run the two outside greedy scans contracting P and P+i respectively,
deleting the rest of C. By [the interface lemma](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels),
off J_C both scans agree with the sent full completion basis.
Thus in both scans we may fix all other currently hidden **same-stage**
groups to the sent decisions, because they miss J_C. Their remaining
orders are known. The unique outside label lost on contracting i
gives its threshold. This lies between the tightened slots and so
identifies at most one original gap. Test its mass and the target
key as before. Each current group contributes one marginal test
of mass at most 4d. Expose those groups and continue. Independence
across groups gives the same iterated probability estimate, hence

    (1/2 − 1/128) E V₂ ≤ O(n) + 16 E A/m₁.

Here the message is fixed throughout. Raw bracket indices and ranks
of later groups are constraints we can drop after using their stated
values to determine the tests. No conditional independence given
those reports is asserted. Combining the two bounds gives

    E(W₁+W₂) ≤ O(n) + 8192 · 16 E A/m₁.

This absorbs in A ≤ m₁n + R(B+W₁+W₂), proving the full statement.

## Verification scope

[Lean](LinearMatroid/HalfGroups.lean) proves that equal multiplicities
force every minimum, checks the group capacity and retained fraction
arithmetic, and verifies absorption for scaled expectations. The
flow construction, probability bound, decoding and comparison tree
remain written proofs. Only expected comparisons under the prescribed
law are bounded. No worst-order linear bound follows.
