# Sweep the triggers in time order

[Rolling back the threshold](ROLLBACK.md) lets later tests recover
earlier misses and isolates the cost of describing those recoveries.

A different way to address [dependence on later probes](../general/LATE_FLOOD.md)
is to make the comparison client run in the same direction as the
hidden decoder. The client does not know the triggers. It sweeps
every anchor threshold and may request many tests per label.
A comparison simulator pays only for the entropy of the replies
plus linear overhead.

**Result.** Write H = 1 + log* n and c = ⌈log₂(16H)⌉. If expected
O(n H c) comparisons do not suffice on all matroids, there are
[record priors](../rivals/HARD_SPLITS.md) on which the following happens
more than n times in expectation in a single prediction traversal.

* At the end of a sweep step s the conditional probability that
  an active label has already passed is below δ = 2^(−(2^20)c).
* Within the very next step, before asking that label another
  question, its probability of having passed **by s** increases
  to at least √δ. Only answers about other labels intervene.
* The label did pass by s. It is an outsider in a closed block
  whose admission the decoder needed by s.

The probability is always for the virtual client, ignoring any
extra comparisons the simulator used. Counts include repeated
labels at different nodes. The implication holds for every
deterministic public rule for choosing among eligible rows.
The obstruction tests a saving of a full factor c over the
[general bound](../general/FLOOD.md). We have not ruled it out.

## 1. Simulating a moving threshold

[Interval clients](INTERVAL_CLIENT.md) remove the retirement restriction
and give a deterministic bound, including for repeated sweeps.

Here is a standalone version of the [stopped path lemma](../channels/STOPPED_PATHS.md).
A client knows a sorted chain. Each of m labels has a slot, the
number of strictly cheaper anchors. A query asks whether slot < t.
On each label thresholds are nondecreasing and the first yes
retires the label. The client can interleave these sequences and
choose thresholds based on any preceding replies. Suppose its
finite transcript X has entropy h bits under a known prior. Then
an exact simulator uses at most **16m + 8h** expected comparisons.
The chain and the client's random tape can be conditioned on.

For each label let L be the largest threshold answered no, or
zero if none. It is a function of X and L ≤ slot. Keep the
posterior given all physical comparisons. For an uncertified
request choose the lower 3/4 quantile w of L for that label.
Test slot ≥ w, then answer the request directly if still needed.
This costs at most two comparisons, with sentinel tests free.

* If the test has yes probability below 1/2, it reveals at least
  1/4 bit about X. The event L ≥ w has probability at least 1/4,
  and on each such transcript the answer is forced. Use expected
  relative entropy of the answer law given X against its marginal.
* Otherwise the event L ≤ w ≤ slot has probability at least 1/4.
  On that event all remaining no answers on this label follow
  from the test, and at most one future yes can cost anything.
  The implementation need not recognise this event. Answering
  the current request directly when necessary ensures it is
  among the last **two** paid requests on that label.

The first case accounts for at most 4h requests in expectation.
In the second case at most 2m successful events occur on each
run, so at most 8m requests in expectation. Multiplying by two
proves the claim. Comparisons implied by the maintained intervals
need no query, and any zero-probability branch can use direct
comparisons. In particular the client need not commit in advance
to a fixed search tree for each row. In fact the proof uses
only retirement at the first yes, not monotonicity of the
thresholds. It also works with H((L_y)_y) in place of h, since
the forced event depends only on that vector.

## 2. The virtual client

At each prediction node of size m take the sorted sample and the
hidden closing plan of [FLOOD §§1–2](../general/FLOOD.md#1-the-hidden-plan).
Keep the deterministic walk with [immediate marking](../general/UNSEEN_FLOOD.md).
Start every nonanchor active. Let a be the chain length. At step
t = 1,…,a+1 perform the following loop.

1. For each active label y compute Q_y = Pr[slot(y) < t] given
   the public virtual transcript. If all are below δ, end the step.
2. Choose any eligible label with Q_y ≥ δ. Ask first whether its
   slot is below t−1. If no, ask whether it is below t. Retire
   on either yes. Recompute all probabilities.

A no on both makes that label ineligible for the rest of the
step. The sentinel step retires all remaining labels. Repeated
thresholds are allowed. Given the history, the entropy of the
three possible outcomes is at most

    H₂(Q_y) + Q_y ≤ (log₂(1/δ)+3) Q_y.

The sum in expectation of the Q_y at tests is at most m, since
each is the conditional probability of a retirement. Thus the
simulator costs O(mc) expected comparisons. The simulator must
keep its extra replies private. For the rest of the algorithm
use only the virtual tests, so that the probabilistic accounting
is on a single well-defined client history. The client can have
enormous uncharged computation.

## 3. Recover the blocks as the sweep passes them

As in [interval decoding](../general/AMBIGUOUS_FLOOD.md), give the decoder
the true local basis, ordered triggers and their anchor positions,
and geometric outsider exceptions with their block numbers.
Process every trigger of position s just after step s in the
original closing order. Position zero is processed before any
tests. Anchor slots are known exactly. The decoder has no access
to future public answers.

An ordinary nonexceptional outsider encountered from a winner of
this block is internal exactly when its slot is below s. A
retirement by the end of step s proves this. Mark in advance
precisely the nonanchor nonexceptional closed outsiders still
active at the end of **their own** trigger step. Call them misses.
For each send k, the number of unseen winners it brings in at
its true admission. Use the fixed walk, testing a given outsider
at most once per block. For a marked label use the reverse
counter on **all** encounters. Its unseen count decreases strictly
between encounters, and equals k only at the true admission.
For any other ordinary nonanchor enter if retired by this step.

Thus the walk reproduces every block by induction, since all
internal ordinary outsiders who have not retired are marked.
It needs neither a lower bound on an external outsider's slot
nor a prediction of that outsider's last crossing. Those lower
bounds will be obtained separately for certifying the split.

At admission a missed y has slot < s. Its first subsequent
test batch is at some t > s. **Predict a yes to the first test**
since slot < s ≤ t−1. The prediction can be made before that
reply, because the walk has reached the admission by then.
Even if t is much later, the probability of slot < t−1 was
below δ at the end of step t−1. Any increase before this first
test is due entirely to other labels in step t. This is the
reason for separating the previous threshold from the new one.

## 4. Charge a miss to information or to a jump

Use the same cutoff as in [posterior probes](../general/POSTERIOR_FLOOD.md).
Let V ≤ 4Hn be nonleaf volume, T all geometric exceptions and
candidate skips with E T ≤ n/2^24, Z the headers and exception
code lengths with E Z ≤ n, and J the changed local basis bits
on descent. Let U count sweep misses over the traversal and
L count those for which the predicted yes had virtual probability
at least √δ immediately before the first test. These L occurrences
satisfy all three conditions in the introduction with s = t−1.

For p = 2^(−c), send the initial basis in n bits, headers as
above, and patches and miss masks at independent rates p.
Each k on a miss uses mass p(1−p)^k. These lists are parsed from
the masks in label order before replaying the sweep. Since
Σ k ≤ m per node, −log₂(1−p) ≤ 2p and pV ≤ n/4, the expected
negative log mass is at most

    8n + c E J + 2c E U.                                      (1)

For clarity, form a subprobability on advice and virtual
transcripts. Draw the advice successively from these reference
masses and generate public replies from their actual conditional
laws given the public past alone, **except** force the predicted
yes answers. Include sample coins, chain sorts, and every public
operation in this simulation. Discard inconsistent branches. On
a true transcript the advice is correct and the log likelihood
gain over the public law is at least the sum of the surprisals
of forced answers less the advice bill. This holds also after
summing out advice, since the true branch contributes. The mean
gain is nonpositive. Each miss outside L saves at least 2^19 c
bits, giving

    2^19 (E U − E L) ≤ 8n + E J + 2 E U.                     (2)

The walk predicts no earlier than the end of the trigger step.
In particular it cannot force the positive answer which it used
to decide an unmarked admission.

## 5. Finish with one population

At every node immediately after the sweep, use **one** shared
record population across the traversal. Branch according to
the same code as in (1), decode the plan using the sweep transcript
and forecast the winner and last-crossing thresholds of FLOOD.
Apply its weighted probes with reward exponent 2^32 c and c
extra comparisons per row. Only these probes certify crossings.
Choose the same minimum-cover candidate as in FLOOD, skip its
triggers, and descend. Both analyses use this same traversal.
The likelihood argument of Section 4 uses the ordinary public
law for these weighted probe replies.

Let R be the number of unresolved true forecasts in this last
search, summed across all nodes. Each earns at least 2^32 c bits
for the true record. The population growth costs at most 2pV,
which fits in (1)'s slack since all four zero charges together
are at most 8pV. Hence

    2^32 E R ≤ 8n + E J + 2 E U,       J ≤ 2(R+T).

The second inequality and the miss bound R+T for the predicted
basis are the [crossing-cover calculation](../general/FLOOD.md#5-why-the-bad-sets-shrink).
If E L ≤ n, (2) and these inequalities imply E(R+T) ≤ n/2^16.
Expected prediction cost is O(n H c). On a record, one
[square repair](../general/POSTERIOR_FLOOD.md#4-why-a-single-traversal-suffices-on-a-record)
then bounds the record rate by O(H c). Finite minimax gives
the obstruction in the introduction as in that argument.
This uses nonuniform comparison trees on real priors. No claim
is made about efficiently computing the posteriors.

A sufficient local condition for absence of jumps is that,
given each entry history, the nonanchor slots are independent.
Other labels' replies then leave the active label's posterior
unchanged. More generally, between the end of a step and a
label's first test at the next step, any likelihood ratio bound
below 1/√δ on the old event suffices. The result only needs
control of actual missed admissions. A large change of probability
elsewhere need not matter.

## Checks

[Lean](../../LinearMatroid/TriggerSweep.lean) verifies the quantile
dichotomy, threshold implications, jump ratio and final error
calculation. The entropy and traversal proofs are written.
[The test](../../scripts/check_trigger_sweep.py) enumerates 216 placements on
three stars under two laws and two probe orders, plus a three-point
burst example. It checks the simulated answers, the walk, the
forced replies and the numerical entropy bounds. At δ = 1/4
the product law has zero jumps and the dependent law has positive
jump counts. These small tests do not establish the asymptotic
bound or show a hard instance.
