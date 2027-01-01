# Pair thresholds below sorting cost

[Coloured thresholds](COLOUR_THRESHOLDS.md) detect all certificates of any fixed length in expected O(n log log(4+n)) comparisons.

There are three sets of labels A, B, T in an unknown strict order,
n labels in total. Each target t in T has an arbitrary public
bipartite graph E_t on A,B. Answer for every t whether

    some (a,b) in E_t has a < t and b < t.

**Theorem.** Expected O(n log log(4+n)) weight comparisons suffice
on every input. All answers are exact. Work on public graphs and
comparison transcripts is free. In particular the bound does not
include reading the graphs.

Roles may overlap by using copies and public tie breaking, placing
a target before key copies of the same label. General graphs work
by copying each key onto both shores. Singletons use diagonal edges.
Consequently the [two-comparison certificate filter](PAIR_CERT.md)
for arbitrary matroids after arbitrary comparison transcripts has
this bound in both polarities. It finds the labels possessing such
proofs. The general optimisation problem need not run this filter.

The construction uses two kinds of sample. Sampling right keys
rules out targets with many witnesses. Sampling targets then gives
a safe price to attach to each right key. A target may have many
right keys incident to a cheap left neighbour even if it has just
one actual witness. It is important that a sampled yes target can
still supply prices **before** the search finds its witness.

## Tools

Take L = ceil(log₂(2+n)) and use independent samples at rate 1/L.
We can afford to sort a constant number of these samples and merge
them in expected O(n) comparisons. Give prices symbolic values in
the hidden order, with two public sentinels below and above all labels.

Two observations let us process much more than linearly many
possible contacts.

* On any specified set of directed comparisons, learn all the true
  ones in expected O(n log₂(2+r/n)) comparisons for r true cells.
  This is [cell spanning](../batches/CELL_SPAN.md) with modular
  rank counting the requested cells. Duplicate queries can share
  their answer. The call is conditional on the specified set, with
  fresh random bits. It works without knowing r.
* In a known sorted list of prices, find the prefix strictly below
  t in O(1+log₂(1+h)) comparisons for prefix length h. Probe at
  powers of two and then bisect. Repeated prices are fine. The
  cost over at most n lists totals O(n log₂(2+H/n)) by concavity,
  where H is the sum of their prefix lengths.

In either observation an expected total of n times a fixed power
of L inside the logarithm suffices, again by concavity.

## A reporter for sorted tags

Suppose each b has a tag p_b in a sorted list of sampled prices
or sentinels. The same tag is used across targets. We want

    H_t = {b : p_b < t and some (a,b) in E_t has a < t}.

Write h_t = |H_t| and H = Σ h_t. For fixed input and tags we can
report all these sets in expected

    O(n log₂(2 + L(1+H/n)))

comparisons. In the existence-only version, testing H_t nonempty,
the H term can be omitted.

Sample left keys S afresh, sort them and merge with the tag list.
For each t,b form the public price

    v_tb = max(p_b, min {a in S : (a,b) in E_t}),

using +∞ for an empty minimum. Report D_t = {b : v_tb < t} by
prefix search on the sorted v's. These are sampled hits, a subset
of H_t. For existence only, test the minimum and finish a target
immediately when it passes.

Put q_t = min over b outside D_t of v_tb. Thus q_t ≥ t. On a
continuing existence test D_t is empty. Request the true cells
a < q_t for all a with a neighbour b outside D_t satisfying
p_b < q_t. Call the returned left keys C_t. For each member of
C_t test a < t, again by the sparse comparison tool. Enumerate
neighbours of these cheap keys outside D_t and use prefix search
on their tags to extract the remaining hits. For existence only,
test the least such tag. Every missing hit has both a and p_b
strictly below t ≤ q_t, proving recovery.

**Why C_t is small.** For a fixed deletion D ⊆ H_t independent
of S, order the left keys by

    w_D(a) = max(a, min {p_b : b outside D and (a,b) in E_t}).

If D_t = D then q_t is the minimum w_D over sampled left keys,
and C_t consists of all keys with w_D strictly below that minimum.
Fix arbitrary public tie breaks for this analysis. If |C_t| ≥ u
then the first u keys of this fixed list missed the sample. Although
the actual D_t depends on S, there are at most 2^h_t lists. Hence

    Pr[|C_t| ≥ u] ≤ min(1, 2^h_t exp(−u/L)).

Sum from u = 1, splitting at ceil(L h_t), to get O(L(1+h_t))
expected candidates. For existence only there is just the one list
D = ∅, counting zero candidates on early success. This proves the
reporter bounds. It would be invalid to condition on the actual
D_t and then assume independent sampling.

## Pass one: limit witnesses

Call b a witness for t when b < t and it has a cheap neighbour.
Let w_t count witnesses. Sample right keys, give sampled keys
their own prices as tags and all others +∞. Run the existence
reporter. Every positive target is finished. For each remaining
target the chance of surviving this stage was (1−1/L)^w_t.

With probability at least 1−n exp(−6L), every survivor has at
most W = 6L² witnesses. This event is only for analysis. No target
is assumed to be negative and no failure probability enters the
answer.

## Pass two: give each right key a safe tag

Independently sample surviving targets and process them in decreasing
order. Initially all A keys are available, all B keys unassigned,
and every tag is −∞. For each sampled t visit the unassigned b's
in a fresh random permutation. Search for a cheap neighbour by
testing available neighbours one by one.

* If a ≥ t discard a from availability for this pass. It fails
  every later sampled threshold too.
* On finding a < t, test b < t. If true, finish t positively
  and **stop visiting keys for t**. Otherwise set p_b = t and
  mark b assigned for the rest of the pass.
* After exhausting the unassigned keys without a yes, finish t
  negatively. Assigned keys are dearer than t.

Every paid neighbour test discards a left key, assigns a right key
or finishes a target. At most one extra comparison accompanies it.
Thus the scan costs O(n) beyond sorting. An assigned key is dearer
than its tag, so using tags in place of actual right prices can
never suppress a true witness. Unassigned keys retain −∞.

For the unsampled survivors run the **full** sorted-tag reporter
with these tags, restoring all A keys. Test the cheapest actual b
in each nonempty returned set against t, by batched
[set minima](../../THEORY.md#verification-and-sampling). This gives
the answer because the set contains every actual witness.

## Why the second pass leaves few hits

Condition on the survivors of pass one. For each b fix the list,
in decreasing t order, of surviving targets t with t < b and
some cheap neighbour of b. This list is defined by the input,
independently of pass two.

Pre-draw a full random permutation of B for each target. At an
entry t of this list, consider the event that t is sampled and b
comes before all witnesses of t. Its probability is

    1 / (L(1+w_t)).

These events are independent **along the list for a fixed b**.
If one occurs, b either already has a higher tag or is reached and
assigned t. No cheap neighbour could have been discarded. Thus every
remaining hit at b with t < b precedes the first such event.

On the good event of pass one this costs at most L(1+W) such hits
per b in conditional expectation. The hits with b < t are actual
witnesses, at most nW altogether. Off the good event use H ≤ n².
Consequently E H = O(n L³), which proves the theorem by the reporter
bound. The pilot permutations can correlate different lists, and
nothing requires their independence.

## Checks and remaining question

[PairThreshold.lean](../../LinearMatroid/PairThreshold.lean) checks
recovery, the fixed-list implication, tag safety and the deterministic
stopping implications. The geometric expectations, certificate
reduction and comparison accounting are written arguments.

[Rank-order simulation](../../scripts/check_pair_threshold.py) checks
184,500 cases against direct evaluation. These include every pair
of graphs on two keys per side and two targets under every total
order, with sampled pilot choices, and 180 larger random cases.
It uses explicit scans in place of the fast comparison tools.

The gap to linear comparisons remains. Taking a constant sampling
rate would make the expected hit and candidate counts linear, but
the algorithm uses the sorted order of the samples. A way to avoid
that ordering would be useful. This argument gives no superlinear
lower bound.
