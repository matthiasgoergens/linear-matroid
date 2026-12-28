# When an early failure needs later answers

[Sweeping trigger positions](../prices/TRIGGER_SWEEP.md) restricts the
possible dependence to a single virtual time step, at the price
of a different condition. It uses an entropy simulator for
adaptive chains of threshold tests.

A pass probes each label once in a publicly chosen order. Suppose
a label survives the pass with a forecast still unresolved. Its
probe reply is rare given everything seen so far. What could have
made that same reply predictable?

Here is a necessary condition for failure of the faster bound
in [posterior probes](POSTERIOR_FLOOD.md). Put H = 1 + log* n,
c = ⌈log₂(16H)⌉ and q = ⌊√c⌋. If expected O(n H c² / log₂ c)
comparisons do not suffice for arbitrary matroids then on a
sequence of record priors the following happens in **at least
three quarters of the passes** of the algorithm below.

* There are Ω(n) expected surviving label occurrences, summed
  across the recursive traversal. On all but 1% by expected
  count, a reply of conditional probability at most 2^(−b/2)
  jumps to probability at least 2^(−b/4), with b = 2^32 c.
* The first probability already conditions on the true local
  basis, trigger header, exception list and earlier replies.
  The extra information consists only of specified threshold
  answers on **later** outsiders that resolve in this pass.
  These outsiders have both long counters from the preceding
  intervals. They cease to be eligible as helpers after this pass.
* There are at least 2^31 times as many helpers as survivors in
  expectation. Even discarding up to 2^20 helpers per survivor
  before computing the second probability preserves the 1% bound.
  The discard rule can see the whole input.

This works for any public probing order, even one chosen adaptively.
The distribution is fixed before the probing policy. Which passes
qualify and which labels they expose can depend on the policy.
The two probabilities use the same prior and the second conditions
on the **values** of the indicated tests with their indices fixed.
It does not condition on the rule that chose those indices.

## The public experiment

Follow [interval decoding](AMBIGUOUS_FLOOD.md) with the immediate
marking walk of [unseen winners](UNSEEN_FLOOD.md). Use both
forecasts at outsiders. Take K = 4⌈log_q(2^26 H)⌉ passes. Use
the cutoff of [posterior probes](POSTERIOR_FLOOD.md#3-discount-the-preceding-passes)
with E T ≤ 2^(−24)n for all geometric exceptions (including
winners) and skipped triggers, and E Z ≤ n for the header and
outsider exception code lengths. Nonleaf volume V ≤ 4Hn.
The hidden walk is unchanged by refinement of slot intervals.

Replace the population searches by [posterior bins](ERASE_FLOOD.md#the-public-algorithm)
with one change. Compute each label's contiguous slot bins just
before probing that label, using its current public conditional
law **including** the earlier replies of this pass. Isolate heavy
atoms and greedily pack runs at mass 2^(−b). Learn the bin in
O(b) comparisons. It determines the binary search replies. Keep
only the intersection with that row's old interval, without extra
cross-row inferences. Include impossible slots in the partition,
and specify arbitrary choices on null histories. Anchor slots are
known. Use free posterior computations or nonuniform finite trees.

Before the first pass use full intervals for nonanchors.
At a node write S for the surviving labels, those with a positive
forecast t straddled by their new interval (lo < t ≤ hi). The
actual bin on such a row contains t−1 and t, so the reply has
public conditional probability at most 2^(−b). Given t and the
earlier public transcript one recovers the bin exactly. Keep one
choice bit per survivor when two forecasts are available.

Write Rᵢ for E Σ |S| across nodes at pass i, R₀ = E V.
The counts decrease. The final cover argument is unchanged,
so E J ≤ 2(R_K + E T) for the changed local basis bits, and
expected misses are at most R_K + E T. The entire prediction costs
expected O(n H c² / log₂ c).

## A local erasure inequality with adaptive side tests

Fix the public history at pass entry and also condition on hidden
data G consisting of the true local basis, trigger header and
geometric outsider list. Let X be the vector of replies in public
probe order. The next label and its bin partition are functions
of the prefix. A message a with reference mass π(a) specifies
a deterministic auxiliary program. Its binary tests on the input
can be adaptive. Write d for its complete answer path, and E_a
for the subset of rows it will reconstruct (it suffices to give
this subset in a). Suppose the true message and path let us
recover each selected reply given the preceding public replies.

For fixed a write P_a for the joint law of the program path and
X on an ordinary input from the conditioned prior, **without**
conditioning on whether the encoder would choose a. Then

    E Σ_{y∈E_a} −log₂ P_a(X_y | X_before, d) ≤ E[−log₂ π(a)].   (1)

To prove this, assign mass π(a), draw the path from its P_a
marginal, then generate X in sequence. Force the selected replies
using the decoder. For every other row use its P_a kernel given
the path and prefix. Discard malformed branches. This defines a
subprobability Q on triples. On a true triple, with P* denoting
the actual joint law including message selection,

    P*(a,d,x) ≤ P_a(d,x),
    Q(a,d,x) = π(a) P_a(d,x) / ∏_{y∈E_a} P_a(x_y | x_before,d).

Apply E log₂(Q/P*) ≤ 0. The argument allows the actual message
to be chosen after seeing the entire input. For a fixed program
the event of reaching d is exactly the conjunction of the tests
along that path, by determinism.

## Which tests to release

Consider the walk using the **old** intervals. Each outsider with
an ambiguous encounter needs at most one token, and there are at
most as many as old unresolved labels. For an ambiguous yes let
j be its index among ambiguous encounters and k the number of
new winners reached there. Call it long if min(j−1,k) ≥ 2^q.
The helper set D consists of exactly those long admissions whose
outsider is outside S. The D sets in successive passes of a node
are disjoint. After resolution no further ambiguous encounter
is possible.

Allow a subset F of D to be discarded. Send the following message.

1. A mask of S using independent probability p = 2^(−c) and a
   forecast choice bit per selected row.
2. At the first old ambiguous question for each outsider, send a
   three-bit instruction. For no ambiguous yes send zero. For a
   short yes send the direction and q bits for the smaller counter
   (the direction is part of the instruction). For a long yes on
   S or F send k at mass p(1−p)^k. For any other long yes use
   the instruction to consult the auxiliary program.

On such a consultation the program evaluates the actual slot
test at the encountered trigger, continuing to do this for that
outsider at its later ambiguous encounters. These are the only
auxiliary tests. For every fixed tape this is a deterministic
walk. On the true tape the entire plan is recovered by induction
on the walk, so the recovered forecasts restore the bins on S.

The path d contains precisely the old ambiguous tests on D − F.
Every one of these is implied by its helper's **new** interval.
For a crossing test this follows from resolution of the last
crossing, and for an internal test from resolution of the own
trigger. Thus at row y every test on helpers already probed is
implied by X_before. Removing those conjuncts does not change the
conditional probability in (1). This proves the later-only claim,
including when the public probe order itself depends on replies.

Use independent masses for the mask and fixed-length instructions,
and the indicated geometric mass for long counts. If the program reads a
variable number of instructions depending on the path, complete
tapes need not form a prefix code across different paths. To
obtain π in (1), include a count of the instructions in advance.
Send it in L+1 bits, L = ⌈log₂ m⌉, then take exactly that many
self-delimiting instructions, rejecting mismatches. This field
costs at most n bits summed over the traversal in expectation
by increasing the cutoff (Σ m/L² is small and L+1 ≤ m/L²).
The three-bit tags specify the following field lengths or code
laws independently of any program answers.

Let f = E Σ |F|. Across the traversal the expected bill is at most

    A = 2n + (c+1)Rᵢ + (q+3)Rᵢ₋₁ + c(Rᵢ+f).                    (2)

Indeed the two zero charges cost at most 4p E V ≤ n by Σ k ≤ m.
One can alternatively send all D counters geometrically too and
run no auxiliary tests. This costs (2) with f = E Σ|D|.

## The basis and headers cannot explain many replies

Write P for the public law at a node and P_G for the law also
given G. For any selected set U of rows, even chosen in hindsight,

    E Σ_{y∈U} log₂[P_G(X_y | X_before)/P(X_y | X_before)]
       ≤ I(G;X | entry) + c E|U| + 2pm.                      (3)

Indeed conditional on G mix over masks of rate p, using P_G
kernels on the mask and public kernels elsewhere. Against P_G
this gains the sum of log₂(P/P_G) on the complement of U, less
the mask bill, on the branch for U. The expected gain of the
mixture is nonpositive. Add the full expected log ratio
log₂(P_G/P), which is the mutual information, to get (3).

For a fixed pass index i the sum of the information terms is at
most n + c E J + 2p E V + E Z. To see this, maintain the entropy
of all pending true bases conditional on the public history.
At entry to the selected pass temporarily adjoin the hidden
header and exception data, at entropy cost at most the expected
description length. Revealing the pass replies decreases expected
entropy by at least the stated mutual information. Drop the extra
data. Replacing a parent basis by the child answers costs at most
the entropy of the bit patches, by the same sparse code as in
[FLOOD](FLOOD.md). Other public observations cannot increase
expected entropy and the initial budget is n. The traversal is
finite and this telescopes over the visited nodes. In particular
the same hidden basis is not charged afresh at every depth.

## Count the transfers

Let r = Rᵢ, s = Rᵢ₋₁ and d = E Σ |D|. Write E₁ for the expected
count in S whose P_G reply probability is greater than 2^(−b/2).
Write E₂ for the expected count in S whose probability with the
later helper answers is less than 2^(−b/4). By (3) applied to
the first exceptional mask, (1) applied with helpers, and then
(1) without helpers plus (3) applied to S,

    (b/2) E₁ ≤ 4n + c E J + c r,
    (b/4) E₂ ≤ A,
    b r ≤ 4n + c E J + c r + 2n + (c+1)r + (q+3)s + c(r+d).

In the third line the left side uses the public bin surprisal
lower bound. That line measures the number of **distinct** helpers,
not the number of individual tests on them.

Suppose the faster bound fails. Use the same record sequence
and [single square repair](POSTERIOR_FLOOD.md#4-why-a-single-traversal-suffices-on-a-record).
Eventually R_K ≥ n/2^17, since otherwise the expected misses
are below n/2^16 and the record rate is bounded by a constant
times the target. Call a pass fast if s ≥ q r. Since R₀ ≤ 4Hn
and the counts never increase, fewer than K/4 passes can be fast.
For each other pass we have

    n ≤ 2^17 r,    E J ≤ 2(r + n/2^24),    (q+3)s ≤ 3cr.

Even with f ≤ 2^20 r, the first two right sides and the part
of the third excluding cd are at most 2^22 c r each. Substituting
b = 2^32 c proves E₁+E₂ ≤ r/100 and d ≥ 2^31 r. In particular
the discard rule can select the worst subset for each realised
traversal subject to its size limit. These are expectation
bounds, not a statement about every realised traversal.

The outstanding problem is to use the **direction** of the
dependence. The proof lets a decoder see particular tests on
later rows. The comparison algorithm does not know the helpers,
the basis or which tests matter. A different probing order
can change all three sets of replies, survivors and helpers.

[Lean](../../LinearMatroid/LateFlood.lean) checks the interval implication,
mass products, pass count and final arithmetic. The probability
proof including the adaptive tape and the entropy telescope is
written. The [finite test](../../scripts/check_late_flood.py) uses 216 orders
on three coupled stars with sequential binning. It checks the
decoder, the likelihood products and the removal of earlier
tests with no discards, input-dependent discards and total
discard. This tests the identities with small thresholds, not
the asymptotic obstruction.
