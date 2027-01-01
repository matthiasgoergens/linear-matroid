# Sample once and solve the two extreme placements

[Projecting the gaps](GAP_PROJECTION.md) certifies incoming winners and charges the remaining uncertainty to repeated nominations.

[Gap capacity](GAP_CAPACITY.md) bounds the number of incoming keys by contraction ranks and reduces the block term under a local rank condition.

[Sampling whole keys](KEY_DONORS.md) reduces the error term for one-sided overlapping cutoffs to O(e H^(1+η)) by protecting donors across repeated labels.

[Adaptive delays](ADAPTIVE_DELAY.md) let the first two answers guide extra comparisons, paying for the choice with a second sample.

The [one-sided recursion](DOWNSET_REPLAY.md) paid for repairing
wrong proposals on two orders per node. Both repairs can be removed.
Use the **same** random keys twice. Put everything else as late
as the transcript permits, then as early. Compare the two answers
on the sampled keys only. Their expected disagreement determines
the expected size of the third and last call.

This gives a sufficient condition for linear comparisons on arbitrary
matroids in terms of an experiment with no prediction algorithm.
One application improves the bound for a single family of overlapping
blocks even when its cutoff rules make mistakes.

## 1. The experiment

Keep the original n labels of M, minimising in strict order.
There are m keys, each with a nonempty bundle of labels in a public
internal order. A legal key order extends a known poset R and expands
by concatenation. We may have a separate initial poset P of labels.
Require every expansion to respect P. Initially the keys are single
labels. Work on the original matroid at every call.

After a preparation using comparisons, update R and choose a set A
of compulsory keys. Take S to consist of A and a fresh independent
rate ρ sample of the remaining keys. Freeze R and S for the next
two calls. Keep the keys of S in their actual relative order.

* **Late.** Assign each key to its earliest weak successor in S,
  defaulting to a last bucket. Use the [delay construction](DOWNSET_REPLAY.md#1-compress-the-keys).
* **Early.** Assign each key to its latest weak predecessor in S,
  defaulting to a first bucket. Break ties topologically in both
  constructions, preserving each old bundle. The early order
  equivalently reverses a late order on the reversed instance.

Each child has at most |S|+1 keys including the possible extra
bucket, whose position is publicly fixed. Suppliers are found by
two batches of set extrema on m keys at expected O(m) comparisons.
For each old relation impose the induced relation on distinct
suppliers. This is valid since supply times are monotone. Include
the public extreme position if present. Child orders are legal
even if they later regroup their keys again. Only comparisons of
real parent keys need to be charged and logged at the parent.

Write L and E for the two greedy bases. Define

    Z = number of x in S − A whose bundle meets L − E.

Here a bundle means the original key's own labels, excluding
everything else assigned to it in the child. A large jump in rank
can cost just one unit. There is no requirement on the other labels.

## 2. How Z pays for all unresolved keys

For each x insert it into S if missing. Compute the late and early
bits on its own bundle with this enlarged sample. Every true bit
is between the early bit and the late bit. Indeed, a sampled key
stays at its actual time and all other keys are weakly delayed or
weakly advanced. Its internal order stays fixed. Apply diminishing
returns independently to each of its labels.

For precision, the earlier bundles in the late test of x are

    strict R-predecessors of x
      ∪ ⋃ {↓y : y in S strictly cheaper than x}.

The later bundles in the early test have the reverse description.
These formulas include all tie cases: a different bundle assigned
to x on the late side must strictly precede it in R. The two tests
ignore x's own sampling coin. Let U consist of keys with any
unequal bits. Conditional on the prepared instance,

    ρ E |U − A| = E Z,      E |U| ≤ |A| + E Z / ρ.             (1)

For compulsory keys we can also count their actual disagreements.
The point of the shared sample is that the two orders agree on the
relative order of all of S even though no one sorts S.

### Recovering the tests from L and E

Use the [occurrence filter](../batches/OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma).
For every old key x make a packet of all labels in the weak
downset of x, ordered topologically by bundle with x last. Duplicate
labels in different packets are parallel copies. The late answer
through the sampled packets, ignoring the default bucket, gives
a sampled basis with packet owners. Indeed the first copy to appear
is precisely at its late supplier. Choose the same public topological
tie order throughout. Dropping duplicates leaves the winning tests
unchanged.

For each unsampled packet, recover all its wins over the cheaper
sample prefix. Explicitly if F is the sampled basis and F_T its
part belonging to sampled keys in T, use the function

    r(Xₓ ∪ (F − F_T)) − |F − F_T|,

where Xₓ is the packet. Subtract its value at ∅. This is monotone
submodular. [Batched spanning](../batches/SPAN_BATCH.md) supplies
a subset of the dearer keys giving the same value as deleting all
of them. Scanning the packet over this larger retained set preserves
each win by equality of total gains and monotonicity of individual
bits. Read off just x's own bits. The reverse-dual computation
uses the complement of E, with reversed internal orders too.

Each full packet gain ignores its own coin, and gains on sampled
packets sum to at most n. Thus the expected sum of queried gains
is at most n/ρ per side. The expected additional cost is

    O(m log₂(2+n/(ρm))).

This argument computes all the single insertions using two solves,
even though packet lengths may be enormous.

### A third call finishes

Log all comparisons, including those made inside child calls at
the parent key interface. Every legal completion of this strengthened
order reproduces the tests for the same random tape. Thus all bits
outside U are fixed across these completions. Delay again using this
strengthened order and U alone. The new order is a legal completion,
and preserves the relative order of the bundles in U. Its basis is
the true basis: after fixing the common decisions elsewhere, both
scans optimise the same minor on U in the same order. When U is
empty use the known bits directly. This is the only place that
uses the comparisons made after the sample was drawn to change R.

## 3. A sufficient condition without an anchor sorting bill

Use an ambient ceiling N ≥ n, b = N/m and a fixed 0 < σ < 1.
Give the node budget Φ(m) = m b^(1−σ), with Φ(0)=0.
Choose a constant λ > 0 so small that 3 λ^σ ≤ 1/2. Take
ρ = λ/4 and suppose preparation on each required regrouping costs
expected O(Φ(m)) and gives, on the actual input,

    E |A| ≤ λm/4,         E Z ≤ ρλm/4.                          (2)

Expectations may include the preparation. It suffices to do this
for m ≥ 2/λ. The two sample calls and the final call each have
expected size at most λm by (1), including the possible extra
bucket. Concavity gives at most half the parent's potential in
expectation across all children. The filter fits the budget.
Bounded calls sort. Thus the expected comparison cost is O(N).
As in downset replay, the hypothetical tree with exact child
answers has finite expected volume, hence is almost surely finite.
Induction up that tree gives exact answers.

One may also stop when the generic repeated-key solver fits Φ.
No property is required of arbitrary minors. Taking N = n makes
(2) a target for the general linear conjecture. One sufficient
way to bound Z is to bound the diameter, in differing membership
bits, of the legal orders agreeing with the **actual order of A**.
The relative order of A is used only in the proof.

## 4. One family of imperfect overlapping cutoffs

Use exactly the [one-sided hypothesis](DOWNSET_REPLAY.md#result)
on the original matroid and P. There are g blocks, each label
in at most d blocks, d fixed. In every extension the winners
can be described, up to e membership errors, by requiring each
label to pass a cheap prefix in every incident block. Put
H = 1 + log* n. For any fixed η > 0 we obtain

    O_{d,η}(n + (g+e) H^(2+η))

expected comparisons. This matches the earlier exact-cutoff
exponent also for varying exceptions. In particular it suffices
to prepare g+e = O(n/H^(2+η)) once in linear expected comparisons.
We have no general construction giving this.

Take N = n + (g+e) H^(2+η) and σ = min(1/20,η/20).
Stop at b ≥ B = H^(1+2σ) using [combined passes](../repair/HYBRID_PASSES.md):
H log₂²(2H+b) = O_σ(b^(1−σ)) in this range. Bounded H is
handled by the same solver. Below this threshold we show that
for arbitrarily small fixed δ > 0 one can use at most λm/4
expected anchors and obtain expected diameter at most δm.
Take δ ≤ ρλ/4.

### Create markers, without finding a proxy basis

Put K = ceil(C b) for a sufficiently large fixed C. In each
block of size s learn consecutive chunks of size ceil(s/K)
(shortening the last) together with maxima. The
[batched selection argument](DOWNSET_REPLAY.md#3-propose-on-repeated-keys)
costs O_{d,C}(m log₂(2+b)) expected comparisons. Put a marker just
after each nonfinal chunk maximum as a release for the next chunk.
Sample original labels independently at rate 1/D, D = ceil(16b/λ),
and give each sampled label its exact position as a release.
Use even positions and odd gaps. Set A to the keys supplying
any marker, so

    E |A| ≤ Kg + n/D ≤ λm/4

for large H since g b/m ≤ B²/H^(2+η) tends to zero.
Propagate maximum releases along the original P, using default
zero. Determine the suppliers of these clocks t by batched maxima.
Public offsets resolve comparisons of markers from one key.

For every y learn exactly which weak P-predecessors x satisfy

    w(x) > t(y).

Write B_y for their number. For fixed y the descending list of
predecessors starts with at most a geometric waiting time before
the first sampled label, so E B_y ≤ D and Pr[B_y > l] ≤ exp(−l/D).
Use [sparse cell reporting](../batches/CELL_SPAN.md) after collapsing
all distinct-key requests to directed key pairs and resolving
same-key tests for free. At most Σ B_y different requested pairs
are true. By concavity this costs O(m log₂(2+nD/m)) in expectation,
which fits Φ. Store the comparisons in R.

### Uniform diameter once the anchors agree

In every compatible order agreeing on A the proxy scan by t with
public topological tie IDs is the same. Its basis W is only for
analysis. The sets of offending predecessors just learned are
also the same. Call y heavy if B_y > l, where

    l = ceil(D ln(C b)),      E #heavy ≤ n/(C b).

Fix any such order w with true basis G. In each block match members
of W injectively to other W members in strictly later chunks,
leaving at most the maximum chunk size unmatched. Indeed serve
the waiting requests from each new chunk, then enqueue its
members. The backlog becomes the larger of its old size and the
number of W members in the chunk. Discard targets unserved in
any incident block or assigned a heavy donor. This discards at
most dn/K + g + d·#heavy labels in total.

On remaining targets draw an arc x → z if x is an offending
predecessor of a donor of z. There are no loops by the chunk
markers. Indegree is at most d l. Every induced graph therefore
has a vertex of undirected degree at most 2d l, so 2d l+1
colours suffice. This graph may depend on W.

For one colour, raise all its targets to their true times and
propagate along P. No donor used by this colour changes time.
As in [the simultaneous transfer](BLOCK_REPLAY.md#why-the-proposals-can-be-reused),
each target in W−G still loses, each assigned donor still wins,
and the target precedes its donor. Each such target either passes
every cutoff, itself an error, or fails one and charges the later
winning donor there. Each error pays at most d times. Consequently

    |W − G| ≤ dn/K + g + d·#heavy + (2d l+1)d e.

The right side is uniform over the indicated orders. Four times
this bounds their Hamming diameter. The first and third terms
cost O_d(m/C) in expectation. The rest is o(m) since

    (g+e) b log₂(2+b) / m ≤ B² log₂(2+B) / H^(2+η) = o(1).

This proves (2). In particular we never determine W, the matching,
the colours or the total order of A. The two extreme placements
need only share that order.

## Checks

[PairedDelay.lean](../../LinearMatroid/PairedDelay.lean) proves
the late prefix formula, both rank inequalities on each label,
invariance under flipping the queried coin and the fair-coin sum
identity. The biased expectation, recursive algorithm and cutoff
bound above are written proofs.

[Small checks](../../scripts/check_paired_delay.py) enumerate
5,519 samples on 224 binary instances, including compulsory keys
and 7,518 partially ambiguous bundles counted over queries. They
check both prefix formulas, the squeeze, the conditional sample
identity and substitution with the unresolved order fixed.
