# A jump can pay back an earlier miss

[Deadline connectivity](DEADLINE.md) replaces the charge for all
recoveries by the minimum needed to connect winners in time.

In the [trigger sweep](TRIGGER_SWEEP.md), information about other
labels can suddenly make an old event likely. Use this information
to move the test backwards. Two decoders analyse the same transcript.
One sees replies only as they happen. The other gets to use late
replies when reconstructing earlier admissions.

With the constants below, failure of the usual repair budget requires

    E D > 16384 n,        E A > 500000 E D,

where D counts residual missed admissions and A counts admissions
missed in real time but recovered retrospectively. Counts are summed
over the prediction traversal. The ratio is between expectations.
The constants reflect our choice of comparison budget. This is
compatible with arbitrarily large H = 1 + log* n, so it does not
improve the unconditional [general bound](../general/FLOOD.md).

## Change one line of the sweep

Keep c = ⌈log₂(16H)⌉, δ = 2^(−(2^20)c). At public time t choose any
eligible active row y, meaning Pr[x_y < t] ≥ δ under the current
virtual history, where x_y is its slot. Set

    u = min { j ≥ 1 : Pr[x_y < j] ≥ δ }.

Test x_y < u−1 and, if false, x_y < u. Retire on either yes.
Otherwise keep the row active, even within this step. End the step
only when no row is eligible. Finish at the sentinel as before.
On zero-mass histories use direct slot searches.

A negative batch strictly increases the certified lower bound.
Positive batches retire the row, so the client is finite. Since
u ≤ t and the probability of retirement is at least δ, the same
three-outcome entropy calculation as in the original sweep gives
O(mc) expected comparisons on m labels by the
[interval simulator](INTERVAL_CLIENT.md). A row may be tested
many times in one step. All probabilities ignore private probes.

## Two readings of a retirement

For an ordinary nonanchor closed outsider with trigger position s,
we know x_y < s. Let t be its retirement time and u its retirement
threshold. Use the same exclusions and exception messages as in
[the original walk](TRIGGER_SWEEP.md#3-recover-the-blocks-as-the-sweep-passes-them).

* The causal walk uses t ≤ s for admission, with a counter for
  every miss t > s. There are A+D such counters.
* The retrospective walk uses u ≤ s instead, with a counter only
  for a residual miss u > s. There are D such counters.

Both tests are sound even on earlier encounters since x_y < u ≤ t.
On marked rows use the unseen counter on **every** encounter in
that walk. Thus both reproduce the true plan. A recovery has
u ≤ s < t, so it really does use a rollback. At the end of step s
the probability of x_y < s was below δ, and at retirement it is
at least δ. Intervening negative replies on y itself can only
decrease that probability at the moment they are given.

## Predict precisely the residuals

The causal decoder knows s for a missed admission by the end of
step s. From then on, at the first batch for this row with u > s
force a yes to the pretest. This is correct since x_y < s ≤ u−1.
Its probability is below δ by minimality of u. Earlier batches
with u ≤ s need no prediction, and they may even retire the row.
The predictions therefore occur exactly once per residual. No
residual mask is needed by this decoder.

Apply [the public likelihood argument](TRIGGER_SWEEP.md#4-charge-a-miss-to-information-or-to-a-jump)
with the causal mask. In the following display letters denote
expected counts. Dividing by c and using c ≥ 1 gives

    2^20 D ≤ 8n + J + 2(A+D).

For the final weighted search use **only the retrospective mask**
and reconstruct after the whole sweep. Keep the reward exponent
2^32 c and the same prediction traversal. The causal decoder
generates these search replies under the public conditional law,
which needs no private mask. The two descriptions are alternatives
for two inequalities, never a joint charge. With R unresolved final
forecasts, T geometric errors and skips, and J patch bits counted
as changed labels, [the same population calculation](TRIGGER_SWEEP.md#5-finish-with-one-population)
gives

    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

If 2^16(R+T) > n, elimination gives the two bounds at the top.
Otherwise the original square repair applies at cost O(n H c)
on record priors. The gap is that the causal walk can still pay
for many admissions the retrospective walk gets for free.

[Lean](../../LinearMatroid/IntervalClient.lean) checks the rollback
implication and elimination with scaled counts. The two coding
arguments are written proofs. [Finite tests](../../scripts/check_rollback.py)
check both walks and the rare pretests on three stars with
twenty joint laws and two row orders.
