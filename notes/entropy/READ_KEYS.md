# Linear comparisons when random inputs are shared a bounded number of times

[Bounded sharing alone](READ_LIMIT.md) removes the pairwise
hypothesis for a single given law.

Let independent random variables feed arbitrary functions producing
n atomless, almost surely distinct keys. Each input variable may
affect at most k keys, with **no bound on how many inputs one key
reads**. Assume the joint distribution of each pair of keys is
dominated by C times the product of their marginals. In particular
pairwise independence suffices. The constants k and C are fixed.

**Theorem (written proof).** For every matroid there is a deterministic
comparison tree correct on every order with expected O_{k,C}(n)
comparisons under this law. Computation with the prior and the
unweighted matroid is free.

More generally let Π be any target order, Z a finite hidden variable,
and Q_z order laws obtained as above. The bound is

    O_{k,C}(n + I(Z ; Π) + D),   D = E_z KL(law(Π | z) || Q_z).

All information is in bits. The solver sees neither Z nor numeric
keys. A useful example has one independent fair bit per graph edge.
Each vertex reads all its incident bits and independent private
noise. On a simple graph k=2 and C=2, however large the degrees.
Indeed given the one shared bit the two keys are independent and
each conditional marginal is dominated by twice its marginal.
See [the rare splits](../channels/RARE_TREE.md) for a separation from product
projections.

## 1. Which events suffice?

We only use the following property of a reference law. Consider
a list of events on single keys or pairs of distinct keys. No key
occurs more than twice. Then

    Pr[all events] ≤ ∏ Pr[event]^(1/(2k)).                     (1)

Indeed each underlying independent variable affects at most 2k
events. Integrate their indicators one variable at a time. At
each integration apply Hölder with exponent 2k to just the factors
depending on that variable, adding constant factors one if needed.
Each affected factor becomes its conditional 2k-norm over that
variable. Iteration gives (1) since repeated norms of the same
exponent combine into a single norm. Take finite input families,
or approximate finitely many events by cylinder events on their
respective coordinates and pass to the limit.

The challenge is that many labels can have the *same* greedy
threshold. We will either use just one event per threshold label
or send enough information to turn all the tests into single-key
events. Encoding the chain itself to finite precision is important.
Conditioning on the actual anchor keys could destroy (1).

## 2. Pilot and frozen searches

Use [anchor information, sections 1–4](ANCHOR_INFORMATION.md).
Lift the target order given z to numeric keys by the reference
conditional law given that order, preserving D. Infinite D is
vacuous. Make these changes.

* Start every stage with a fresh chain and forget point status
  between stages as in [block anchors](BLOCK_ANCHORS.md). Keep
  the active minor by contracting certified winners and deleting
  certified losers. Each stage's public history retains only
  the tape used, all pilot reports, and each active label's fate
  (contract, delete or continue). Discard the frozen search traces
  and promotion orders after making these decisions. Compute all
  later posteriors using exactly this history.
* Use m doubling from a large integer m₁. Set d=2^(−m),
  T=ceil(γs+nd) pilots for s active labels and fixed small γ>0.
  Run the entire pilot list. Freeze the design at a uniformly
  random prefix before the last pilot. Promote heavy hits in
  groups of size at most 4d^(−4) as before. The pilot coin for
  insertion after a heavy hit has probability d. Sort all survivors
  instead of starting a stage with m ≥ log₂ n.
* Use reference marginal quantile spacing d²/8 instead of d/8 in
  the **analysis**, overlaying all n grids into at most 8n/d²+2
  bins. Call a light hit excessive if its outward rounded bracket
  has marginal mass greater than √d. The public search still uses
  posterior mean reference masses, heavy singleton gaps of score
  above d, and at most 4/d groups per key.

Write A=Σ ms over executed stages. The sum of the two completion
charges equals the survivor count at each stage. Write W for the
sum of m over nonexcessive light charges, B for the sum over other
charges. The cited estimates give

    A ≤ m₁ n + 2(W+B),      E B = O_γ(n + I(Z ; Π)).             (2)

For clarity, the crowded-gap argument only uses the current
fresh chain. The excessive-hit argument uses the pilot report
information about Z and the chain bin indices. Rounding adds at
most d²/4. The insertion entropy estimate stays O(mdT) since the
logarithm of the number of bins increases by at most m. The
information about Z still telescopes since all pilots remain public
and the fate vector is a function of order and tape. No independence
of reference keys is used for these estimates. Comparisons including
the terminal sort cost O(m₁ n + A + W+B).

## 3. The common message

Fix z and the independent tape. Keep the last good charge per label,
breaking orientation ties arbitrarily. Doubling and two orientations
lose a factor at most four. Keep the heavier orientation overall.
Its selected arrows i → y have weight m at the chosen stage, of
total V ≥ W/8. The destination y is the threshold label in that
completion. For a left charge it is the earliest exchangeable outsider
of the winning i. For a right charge it is the latest exchangeable
member of the basis for the losing i.

Send a prefix message consisting of the orientation and the following
data at each stage.

1. Send the T pilot reports in m+3 bits each, and the s fates.
   These determine the next active IDs and allow exact replay of
   every pilot design. The next minor, stage length and stopping
   rule are known.
2. Send bits per active label for basis membership in the chosen
   completion and selection as a source. Send the multiplicities
   of all the threshold labels in unary with terminators. These
   O(s) bits determine every arrow by [threshold uniqueness](HALF_GROUPS.md#2-a-short-description-of-all-thresholds).
   Indeed the family of feasible exchange sets is known, and
   equal counts force equal sums of positions in one realising
   order. Strict optimality in each set forces termwise equality.
3. Send the sorted bin indices of the frozen chain. With u anchors
   use a fixed length ceiling of log₂ binom(8n/d²+2+u,u), padding
   the grid if needed. The ID order and u follow from the pilots.
   The expected length is O(1+mdT) by concavity, E u ≤ dT and
   T ≥ nd, conditioning just on stage entry.

The common expected length is at most

    O(n) + (2γ + O(1/m₁)) E A.                                (3)

Here Σ mnd = O(n), and the pilot ceiling costs at most one extra
report per stage with nd > 1. No public posterior uses the private
parts of the code. In particular we do not need to send the groups
of all labels that will be selected later.

## 4. A test on at most two keys

Fix **one message**, without conditioning the reference keys on
its occurrence. For each arrow i → y of weight m the position of y
in the completion determines at most one possible search group for
i. Only its category is needed, an anchor or an elementary gap.
The threshold must lie strictly between the two slots of i, so an
anchor at an outer boundary cannot work. If y is a nonpoint its
group tells us the first or last elementary gap, according to the
completion. A promotion has a heavy singleton gap so its category
is the same with or without promotion. Frozen anchors are known.

If given that category, require the numeric key i to lie in the
outward rounded bracket of the forced group. Reject missing groups,
heavy groups and rounded mass above √d. This is a fixed single-key
event of probability ≤ √d. It is necessary for the message.

Without the category, infer y's frozen group by comparing its key
to the encoded bins of its group boundaries. If y is itself a frozen
anchor its category is already given. Otherwise allow automatic
success if y is in any bin of these boundaries. There are at most
8/d boundaries, each of marginal mass ≤ d²/8 **for y**. Outside
this exception the group follows from the bin order. Apply the
preceding test to i using that category. The resulting fixed event
on i,y is necessary for the message and has probability at most

    d + C√d ≤ 2^(−m/4)

for large enough m₁. Indeed under the product of the two marginals
the required bracket has mass ≤ √d for each y. Pair domination
applies before conditioning on any data. Bin endpoints have zero
probability.

## 5. Popular thresholds

Let R be the sum, over distinct destinations across all stages,
of their largest
incoming weight. This is determined by the common message.

* If R ≥ V/(64k), keep one maximum-weight arrow per destination.
  Each key is now a source at most once and a destination at most
  once. By (1) the probability of this message is ≤ 2^(−R/(8k)).
* Otherwise send the frozen group of each destination at every
  stage requesting it, once per destination per stage, skipping
  anchors. These reports cost at most 4R bits since m doubles.
  Apply just the single-key tests to all sources. The probability
  of this extended message is ≤ 2^(−V/(4k)) by (1).

In the second case the extra length is ≤ V/(16k). Consequently
in either case the negative log reference probability minus extra
length is at least V/(512k²). Data processing to the message and
the entropy bound by prefix length give

    D ≥ E W/(4096k²) − O(n) − (2γ + O(1/m₁)) E A.

Choose γ sufficiently small and m₁ sufficiently large in terms
of k,C. Substitute (2) and absorb the E W term to obtain the
theorem. All histories outside the support can use arbitrary
well-formed searches. The interval certificates remain valid.
Fix a tape of at most the mean cost under the target law.

The same argument works for any reference satisfying (1) and
the pair bound. Even the latter can be weakened to a power bound
on the reference probability of events of small pair-product mass,
changing the constants. This is a comparison theorem with free
structural computation. The probabilistic proof is on paper.

[Lean](../../LinearMatroid/ReadKeys.lean) checks the report length,
popular destination alternative and absorption arithmetic.
[Finite tests](../../scripts/check_read_keys.py) exercise both orientations,
rounded-bin collisions, promotions and repeated destinations.
They check the decoding implications, without simulating the
probabilistic analysis or the entire multistage algorithm.
