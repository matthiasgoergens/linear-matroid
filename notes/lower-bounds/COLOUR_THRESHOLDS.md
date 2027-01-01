# Detecting short certificates of every fixed length below sorting cost

For each target t give any family of sets of at most k keys. Does
one set consist entirely of keys cheaper than t? With n labels,
including the targets, we can answer **all** the questions in

    O_k(n log log(4+n))

expected weight comparisons on every input. Answers are exact.
This extends [pair thresholds](PAIR_PILOTS.md) to every fixed k.
It applies to arbitrary overlapping families. In particular it
finds all labels with a [certificate of length at most k](PAIR_CERT.md)
in either direction after any comparison transcript on a matroid.
It does not require that every label has a short certificate.

For example at k = 3 the questions can specify a different list of
triangles, or arbitrary triples, for every label. The input families
may have enormous descriptions. Only weight comparisons are charged.

## Inductive statement

Use n ≥ 1 labels in a strict hidden order. Keys may also be targets.
Every target t has a public list of records

    (colour c, tag p, keys x₁,…,x_k).

The tag is a label from a common **known sorted list** or the
sentinel −∞. Colours are arbitrary public identifiers. A record
passes if the tag and every key are strictly below t. Report the
colours with a passing record at each target. Let H be the total
number of reported (target,colour) pairs. Set L = ceil(log₂(2+n)).

**Claim.** Expected O_k(n log₂(2+L+H/n)) comparisons suffice.
H need not be known. The ordinary threshold problem uses one
colour, tag −∞, and repetitions to pad shorter nonempty sets.
Empty sets settle their targets immediately. For k = 0 take the
minimum tag for each colour, sort these minima by the supplied
order, and find the passing prefix at each target by doubling
then binary search. The cost is O(n log₂(2+H/n)) by concavity.

We will use [sparse cell reporting](../batches/CELL_SPAN.md) in
one place. On a specified list of comparisons it finds all true
ones in expected O(n log₂(2+r/n)) comparisons when r are true.
Use the modular function counting requested cells. The bound is
conditional on any earlier transcript defining the requests, with
fresh random bits.

## Drop the first key

Assume the claim with k−1 keys. Write a for the first key.
The following three calls all reduce to k−1 keys.

1. Sample each possible a independently with probability 1/L.
   Sort the sample and merge with the sorted tag list. This costs
   expected O(n). Keep records with a sampled, replace their tags
   by max(p,a), and drop a. Recursively report colours. At each
   target discard every record of every colour just found there.
2. On the remaining records ignore the original colours. Find every
   **participating** pair (t,a), meaning some remaining passing
   record at t has first key a. The procedure below does this using
   one call on k−1 keys.
3. Keep the remaining records whose (t,a) participated. Drop a,
   retaining the original tag and colour, and recursively report
   the remaining colours. This is exact because every retained a
   is cheap, and every passing record survived this last filter.

Let K count participating pairs at step 2. For a true colour at
one target let s be the number of different first keys among its
passing records before sampling. All s have to miss the sample
for this colour to survive. Thus

    E K ≤ Σ over true colours at their targets of s(1−1/L)^s ≤ L H.

No independence between colours is needed. The first and third
calls each report at most H colours. It therefore suffices by
concavity to handle step 2 in expected O_k(n log₂(2+L+K/n))
comparisons on its own input.

## Reporting participating keys

Here a record at t with first key a is **eligible** if its original
tag and all k−1 remaining keys are cheaper than t. A pair (t,a)
is eligible if it has any such record. Participation also requires
a < t. Eligibility by itself could be very dense.

First fix a denominator D ≥ L. Sample targets independently at
rate 1/D, sort them, and merge their prices into the tag list.
Scan sampled targets from dearest to cheapest. Initially every a
is unassigned, with lower bound b_a = −∞.

At t visit unassigned first keys. For each, look for an eligible
record. Test its tag and remaining keys until one fails or all pass.
A failing label may be banned globally in these **tail positions**
for the rest of this scan, since all future thresholds are lower.
Skip every record containing a banned tail label. Upon success
test the first key.

* If a < t report (t,a) and leave a unassigned for later targets.
* Otherwise assign b_a = t permanently for this scan. The key can
  never participate at a later sampled target.

This reports the sampled answers exactly. Apart from sorting and
merging, the cost is O_k(n plus sampled reports), since each tested
record bans a label, assigns a key or reports a distinct pair.
The bans are strictly local to this scan.

For **unsampled** targets restore the records, change each tag to
max(p,b_a), use a as its colour and drop the first key. The new
tags are already ordered. Apply the induction hypothesis. Every
true participant is reported because b_a ≤ a. Use sparse cell
reporting to filter the resulting pairs by a < t.

For fixed a list all eligible targets t ≤ a in decreasing order.
The first sampled entry, if any, forces b_a at least that high.
Hence any false report in the recursive call must be in the
initial unsampled segment of that list. Its expected length is
at most D. Writing R for the number of reports before filtering,

    E R ≤ K + nD.

These estimates hold for each fixed input. They do not require
knowledge of eligibility or an oracle for any of these lists.

## Unknown K and the cost of retries

Use fresh trials with D_j = 2^j L, j = 0,1,… . Abort a scan
immediately after n+1 sampled reports. Discard all its work.
Only the first completed scan makes a recursive call. Each reached
trial costs expected O_k(n) before recursion. Its abort probability
is at most K/(nD_j) by Markov's inequality.

Let j₀ be the first index with D_j ≥ 2K/n. The expected number of
trials is O(1+j₀), and j₀ = O(log₂(2+K/n)). For clarity, the
last scan is biased by the stopping rule. To bound its recursive
output size, imagine completing each reached trial even on abort,
just for analysis. The expected contribution of trial j to the
chosen R is bounded by

    Pr[reach j] (K + nD_j),

because its fresh sample is independent of being reached.
For j = j₀+i the reach probability is at most 2^(−i(i+1)/2)
by multiplying the abort bounds. Summing gives

    E R_chosen = O((1+j₀)K + nL).

This also proves almost sure termination. By concavity the one
recursive call and its sparse filter cost expected
O_k(n log₂(2+L+K/n)), as required. This finishes the induction.
One can cap the number of trials by using an empty sample as soon
as D_j ≥ 2n, since K ≤ n² for participation.

## Verification and scope

[ColourThreshold.lean](../../LinearMatroid/ColourThreshold.lean)
checks recovery after projection, the missed-witness implication,
safe filtering, the stopping implication and the ban rule. The
comparison recurrence and probability bounds are written proofs.

[Simulation](../../scripts/check_coloured_threshold.py) compares
the recursive answers to direct evaluation on 31,220 instances,
including all 30,720 choices of orders and record subsets in one
five-label family, and tests a separate dense case that triggers
a retry. Explicit scans stand in for the fast subroutines.

The hidden constant grows with k. The sorting of samples and the
logarithmic cost of reporting sparse comparisons still leave a
gap to linearity. The certificate filter asks for information
beyond an optimal basis, so its complexity is a separate question.
