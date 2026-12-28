# One comparison per query after sorting a shared sample

[Comparing price regions](PRICE_REGIONS.md) reduces the dependence on
the number of quota runs from linear to square root.

The [uniform contraction forecast](CONTRACTION_COST.md) extends to
crossing quotas. The sample need not tell us which labels will win.
It only has to suggest a short sequence of nearly tight constraints.

Use n labels with fixed strict prices and a family of f ≥ 1 upper
quotas (S,k). Consider an instance on m live labels, with true
winner set G satisfying all its quotas. Suppose every cheap prefix P
(including the empty and full sets) has a witnessing row with

    |G ∩ P| = k + |P outside S|.

Moreover we can choose witnesses increasing by inclusion as P grows.
Let h count the fewest runs of identical rows in such a choice.
This is a property of the hidden order. All quotas upper-bound the
left side. The family itself need not be nested.

**Forecast theorem.** Take an integer a ≥ 1. Sample the original labels
independently at rate 1/a and sort the sample, costing expected
O((n/a) log(2n)) comparisons. For each instance fixed independently
of these coins, the algorithm specifies one threshold per live label.
Testing a label against its threshold takes at most one comparison,
and the expected number of wrong bits if all were tested is

    O(h √(m a log(2f))).                                        (1)

We need neither h nor any error guarantee as input. We can use the
same sample for every instance. We do not claim simultaneous accuracy
against a choice of instance made after seeing the sample.

## Contraction questions

In an arbitrary matroid use the family of cyclic flats with their
ranks. After contracting R and restricting to live labels, use

    (S intersect live, r(S) + |R outside S| − r(R))

for each original cyclic flat S. These are valid since the rank of
R together with any live set P is at most r(S) + |(R ∪ P) outside S|.
To see equality for some S, take the closure of R ∪ P and remove
its restriction coloops. Every coloop is in R ∪ P since that set
spans. Removing them leaves a flat which is the union of all circuits
in the closure, hence cyclic. This choice increases by inclusion
as P grows. Greedy attains the prefix ranks in the minor.

Take a = ceil(log₂(2n)). For [random contractions](RANDOM_SLOTS.md)
compute the forecast at each step using just the contracted set R,
the live set and the sorted sample. Conditional on R the next label
is uniform on the live set, independently of the sample. Ask just
its one comparison. If hₘ is the run count with m remaining, we get

    expected mistakes ≤ O(√(a log(2f)) ∑ₘ E[hₘ]/√m).

In particular with at most H runs this is O(H √(n log(2n) log(2f)))
in expected linear comparisons. Bounded H and f recover the uniform
rate. Even H = n^(1/4) with polynomial f gives sublinear error.
The general bound can be vacuous. It is the actual sequence of
tight rows, rather than every possible chain, that enters the sum.

For a single original optimum, test every label and apply
[repair](../general/KEY_SEAL.md) with its overhead P per mistake. This gives
exact expected linear comparisons when

    h² log(2f) log(2n) ≤ n/P².

This requires no hereditary hypothesis. Even when the bound fails,
repair remains exact. Structural work throughout can be exponential.

## Choose how closely to fit the sample

For a prefix P define its sample score for a row by

    estimate(S,P) = k + a |sample ∩ (P outside S)|.

Only the gap index j = |sample ∩ P| in the sorted live sample matters.
Write D for the largest absolute score error over every prefix and row.
The algorithm does not know D. Set a public integer baseline

    B = ceil(√(m a ln(2f)) + a ln(2f)).

Skip empty instances. For any integer d ≥ 0 call a row plausible in
a gap if its estimate is within 2d of the least estimate there.
Find a nested sequence of plausible rows, one per gap, minimising

    q (B+d)

over both the sequence and d, where q counts its runs. This is free
dynamic programming on the scores. Only zero and rounded-up half
differences from the minimum need be tried. Treat duplicate sets
with different quotas as separate rows or keep only the smallest cap.

For label x use the gap counting sampled labels strictly cheaper
than x. Forecast a win iff x lies outside its assigned row. We need
not find the gap. Nestedness means x enters the rows at some first
index j. If j is zero it always loses, if absent it always wins.
Otherwise predict a win iff x is no dearer than the j-th sample
label. Equality of labels is free.

## The deterministic mistake bound

At d = D every exact witness is plausible. Choose its value at
the first prefix of each gap, so q(B+d) ≤ h(B+D) for the algorithm's
chosen pair. At **every** prefix of its assigned gap the chosen row
has true slack at most 2D+2d by comparing its score to an exact witness.

The identity that handles crossing sets is

    k + |P outside S| − |G ∩ P|
      = (k − |G ∩ S|) + |(G ∩ S) outside P| + |(P ∩ Sᶜ) outside G|.

All terms are nonnegative. In one run apply this at the first
prefix of the first gap to bound future winners inside S. Apply
it at the last prefix of the last gap to bound past losers outside S.
Those are the two kinds of mistakes. At most one further label,
the sample label immediately following that last prefix, uses this
run. Therefore the total number e of mistakes satisfies

    e ≤ q(4D+4d+1),      B e ≤ 5h(B+D)².

The second inequality uses B ≥ 1 and the minimisation above.
This is why the algorithm can adapt its tolerance without knowing D.

## The chain need only come close

Keep the exact prefix rank formula, but allow the nested chain used
for analysis to be approximate. For any integer u ≥ 0 let h(u) be
the shortest nested sequence with slack at most 2u at every prefix.
An impossible choice costs infinity. Exact minimisers need no longer
admit a nested choice. The very same algorithm satisfies

    E e = O(min over u of h(u) (B+u)).

Indeed the proposed approximate witnesses are plausible at tolerance
D+u. The chosen rows still have true slack at most 2D+2d, since we
compare them to the exact minimum separately at every prefix.
So the right side of the deterministic budget becomes
5h(u)(B+D+u)(B+D). Take expectations using the second moment below,
then minimise. No value of u needs to be guessed by the algorithm.

For instance, add the empty and whole-set rows with their actual
ranks. If the cheapest r labels have nullity at most t, where r is
the rank, the two rows alone have slack at most t on all prefixes,
switching once at position r. This works even if the full cyclic
chain is long. The calculation does not require knowing the switch
price or the nullity.

## No union bound over prefix lengths

For a fixed row the errors are partial sums of independent centred
increments, zero on the row and a times a Bernoulli(1/a) minus one
elsewhere. Absolute increments are at most a and total variance at
most ma. For either sign and 0 < λ < 1/a the exponential of λ times
the partial sum, divided by the product of the increment moment
generating functions so far, is a nonnegative mean-one martingale.
The log of the denominator is at most λ²ma/(2(1−λa)) by expanding
the exponential and bounding moments of order j ≥ 2 by a^(j−2)
times the second moment. Stop at the first crossing of t or the end.
Taking λ = t/(ma+at) and summing over rows and signs gives

    Pr[D ≥ t] ≤ 2f exp(−t²/(2(ma+at))).

Thus for u = ln(2f)+s, s ≥ 0, the chance D exceeds
2√(ma u)+4a u is at most exp(−s). Integrating gives E[D²] = O(B²).
It follows that E e = O(hB). If m ≥ a ln(2f) this is (1), and
otherwise the trivial e ≤ m suffices.

[Lean](../../LinearMatroid/QuotaForecast.lean) proves the run bound on lists,
the score inequalities and the adaptive budget calculation. The
probability analysis and matroid application are written proofs.
[The executable check](../../scripts/check_quota_forecast.py) enumerates sample
masks and orders on three small binary examples and exercises a
600-label crossing family. It checks comparison counts for queries,
excluding the initial sample sort.
