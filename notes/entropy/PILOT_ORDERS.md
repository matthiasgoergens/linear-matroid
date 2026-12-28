# Only the order seen by the pilots matters

The [pair-separating cut bound](ARROW_CUT.md) can charge a lot of
information never used by the algorithm. Here is a smaller parameter.
In particular it is small on the random lists at the end of that
note, even though **every** full-order cut with constant separation
has superlinear cost there.

## The replacement theorem

Run the algorithm of ARROW_CUT, with the cap specified below.
Keep the true prior Π and hidden cut C with separation at least 1/h.
Let R denote the independent random tape. After seeing the run,
couple it to **any** random strict order Σ satisfying these rules.

1. In each prediction preserve the order of anchors. At each pilot
   preserve the sampled label's group report against the then current
   anchors, using the actual design. Use the appropriate orientation
   for each call.
2. If the pilot has a separated light hit, the true arrow partner
   must still lie in the reported open bracket under Σ.

These rules apply across all calls before emergency fallback,
including any unfinished prediction. They impose nothing on the
final batch, promotion sorts, filter answers or greedy decisions
under Σ. In particular the true arrows used in rule 2 need not be
the arrows of Σ. One global Σ suffices, and Π is always feasible.

Put J' = I(Σ_A ; Σ_B | C,R). There is an exact comparison tree with
expected cost

    O(h (n + J')).

The algorithm never sees the coupling. It uses the true prior,
including when calculating posteriors. The theorem is an inequality
for that particular algorithm, so it is legitimate to optimise the
coupling after specifying it.

### A bounded trace

Use a budget B ≥ n large enough that an independent exact solve
of the original input costs expected O(B) on every order. For
example B = ⌈n(1+log₂(2n))^(1/4)⌉ suffices by [FLOOD](../general/FLOOD.md).
Count the size s of each call at entry, one unit for each pilot,
and one unit per actual filter comparison. If the budget is reached,
abandon the whole computation and invoke the independent solve.
Check after each charge, before any further work. The counter is
at most B+n. Empty calls cost nothing. This is an accounting rule,
not a limit on the actual comparison count.

The identity for pilot scores still holds counting completed stops
on the left and charged pilots on the right. At each reached draw
all choices are available, even when choosing a pilot would reach
the cap. In that case read the one pilot report before abandoning.
Unused stops beyond abandonment contribute nothing. In particular
the crowded estimate still holds, inserting the last heavy pilot
conceptually if necessary. Conditional on starting a prediction
the expected number of pilots is at most s. Filter costs including
any partial executions are bounded by full executions with the same
fresh randomness and true child answers. Hence the expected counter
is O(V), where V is expected total size started, and the emergency
solve costs O(V) in expectation. As before interrupted calls only
decrease the total volume of children started. For calls with no
completed prediction use zero misses in that calculation.

### Why the information proof survives

Condition throughout the information calculation on R. At a reached
public history the posterior of Π is unchanged by additionally
specifying the tape, because it was independent initially and the
history records the coins used. In particular every light report
still has probability at most 2^(−m). Do **not** condition the
stopping identity on future coins. That identity uses only the true
order, C and actual searches, before coupling to Σ.

Start the two private variables with (C,Σ_A) and (C,Σ_B). Their
initial conditional information is at most n + J'. During each
prediction attach the actual arrow message and anchor counts as
before, using Σ for the counts. These counts can be sent at
O(s) total potential increase since the anchors stay ordered.
By rule 1 the pilot report is local to its side given C. The other
side guesses it from the **actual arrow identity** and the
**replacement position**. By rule 2 every separated light hit
implies a correct light guess. The converse is unnecessary.
Apply the binary divergence bound to correct light guesses, a
function of the report and opposite data. This pays at least
m times the probability of a separated light hit minus one.

At a stop retain publicly **only the prediction mask** from the
final batch and promotion sorts. Later posterior updates ignore
their internal answers. This change to the algorithm is essential.
It costs at most s bits of potential even if Σ and Π completely
disagree on the batch. The child inputs and predictions are public.
Filter comparisons can be made public one bit at a time. As in
ARROW_CUT a completed child answer follows from the public
predictions, filter transcripts, unweighted data and coins. No
state of discarded searches is needed by a later call.

The volume proof now applies unchanged with initial information
at most n + J' and an adjusted absolute constant K. The cost of
a prediction is O(ms) in expectation. All bounds precede fixing
a deterministic tape.

## A test using only probabilities of posets

Here is one way to bound J' without constructing the coupling
explicitly. Use a fixed fair independent colouring, h = 2, and
no initial partial order. For a fixed tape, partition inputs into
records as follows.

* Record all public answers (including prediction masks) and all
  arrow messages. At each pilot also record whether the true
  partner exists and lies in the light bracket, regardless of
  colour. These extra bits are private to this counting argument.
* Each record w specifies a poset P_w. Require all pilot search
  comparisons and, on each recorded hit, the two inequalities
  putting the named partner in the bracket, omitting sentinels.
  Anchor insertions use heavy singleton gaps, so these comparisons
  preserve anchor order inductively. The true input extends P_w.

For fixed m there are at most 2^(aB) records for an absolute
constant a, and each poset uses at most aB generating comparisons.
Indeed the tape and public answers determine the next operation,
including the label sampled, the designs, and all child calls.
Each pilot needs O(m) bits, each prediction and arrow table O(s),
and each filter comparison one bit. Use fixed fields or a prefix
code and enlarge a to include padding. There is no charge for naming
a different opponent in every comparison.

Write p_w for the true probability of a record at fixed tape and
q_w for the fraction of uniform permutations extending P_w. Choose
Σ uniformly among its extensions. Then

    J' ≤ E_R Σ_w p_w log₂(p_w/q_w) + O(V).

Here V still denotes expected total volume. To see
the possible overlap correction, record also the arrow messages,
hit bits, prediction masks and filter outcomes as a string Z.
Given Σ, R and Z one can replay the whole record. Only the pilot
answers are missing from Z, and the comparisons in P_w recover
them. Z costs O(started volume + number of pilots + filter comparisons) bits
in a self-delimiting stream, hence O(V) on average. Under the
uniform order law the two induced suborders are independent at
each fixed cut. Thus, using colour-independent records and coupling,

    J' ≤ log₂(n!) − H(Σ | R)
       = E_R Σ_w p_w log₂(p_w/q_w) + H(w | Σ,R).

The last term is at most H(Z | R). The O(V) overhead is
independent of m and can be included in K **before** choosing m.
Equivalently use the positive part of the log ratio for an upper
bound. The test only needs p_w ≤ Pr[Π extends P_w].

## The random lists revisited

Take N = ⌈2^(n√log₂ n)⌉ independent uniform orders as in the
[obstruction](ARROW_CUT.md#a-limitation-even-with-order-dependent-cuts).
With probability tending to one their uniform empirical law obeys,
simultaneously for every poset P given by at most aB comparisons,

    Pr[Π extends P] ≤ 2 Pr[uniform order extends P] + N^(−1/4).

For each P the failure probability is at most exp(−2√N) by the
bounded independent sample inequality. Even all 2^(n²) relations
fit the union bound. This is independent of how the algorithm
designs its probes using the list.

For records with q_w ≥ N^(−1/4) the positive log ratio is at most
log₂ 3. The other records together have mass at most
3 · 2^(aB) N^(−1/4), and their positive log ratios are at most
log₂(n!) since a realised poset has a linear extension. With
B = ⌈n(1+log₂(2n))^(1/4)⌉ this contribution is o(1).
Consequently the replacement argument gives linear comparisons
on these priors for every matroid. The list can simultaneously
have the large-suborder uniqueness property of ARROW_CUT.
This separates the information parameters. It does not establish
that the replacement cost is always linear.

[Lean](../../LinearMatroid/PilotOrders.lean) proves that a consistent
order and the auxiliary bit stream recover a unique transcript on
any finite replay tree. The rounding, gap and volume lemmas are the
same Lean results used in ARROW_CUT. The information argument and
comparison-tree construction are written proofs.

[A small check](../../scripts/check_pilot_orders.py) enumerates 720 orders under
a nonuniform prior, with four adaptive binary probes and actual
exchange partners. There were 200 records and 9,190 compatible
record-order pairs. A single order extended as many as 24 records,
but replay with the auxiliary bits was always unique. The computed
ratio term was −2.886 bits and the overlap correction 3.006 bits,
giving the observed deficit of 0.120 bits. This tests the overlap
calculation, not a complete recursive run.
