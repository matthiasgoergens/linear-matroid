# Earlier reports can replace the path to the trigger

[Sequential bins](NESTED_REPORTS.md) give strict nesting at both
ends and geometric decay of the number of possible dates.

In [witness paths](WITNESS_CLOCK.md) the decoder follows a path from
a residual to its own trigger. Here the path can end at an earlier
report, even one about a different block. All three decoders below
analyse the same [rollback](ROLLBACK.md) run. There are no new
comparisons.

Write D for the expected residual count across a prediction traversal.
Use b = 2^20 and consider failure of the usual square repair budget
R + T ≤ n/2^16. On such a traversal the **expected number of
residuals having any of the following shortcuts is less than D/2^18**.
Lengths are measured in exchange edges inside a hidden block and
the radius is 2^18. Constants can be changed by increasing b.

1. A path to the trigger, or to another residual in the same block
   that retired strictly earlier at a threshold no larger.
2. A path to a winner x with an edge to a later outsider z for which
   the public history already certifies slot(z) below the target's
   retirement threshold. The crossing edge itself costs no radius.
   A terminal outsider is allowed.
3. Pick one split value per closed block, even in hindsight. A path
   to any other vertex in the block whose slot is at least the split
   and publicly known below the target's retirement threshold.
   Require the target's largest failed threshold to be at most the
   split. This bound holds for the **best simultaneous choice** of
   splits. The source may be cheaper than the target.

The history in each case ends just **before** the target's retirement
batch. Public means the virtual answers, sorted anchors and other
public information, excluding the simulator's private comparisons.
Use the same meaning for every earlier attempt to predict the batch.
Conditional probabilities and the simulator are exactly those of the
original sweep. All counts, including the failure condition, are in
expectation, with no conditioning on the realised failure of a run.

One consequence is a strong order restriction. Remove the residuals
counted by the first shortcut. Within any set in a block of pairwise
internal distances at most the radius, the remaining residuals must
have **strictly decreasing retirement thresholds** in chronological
order. A nondecreasing pair would have removed its later member.

## One message for a whole family of paths

Work separately for each of the three experiments. Choose targets
and one witnessing path per target. Let E consist of the union of
the internal path edges, oriented winner to outsider. Transmit the
degree of each label in E. The decoder knows the local optimal basis,
so it knows the side of every endpoint. It never receives a pairing.

Build U from **all** edges that occur in at least one realisation of
these degrees in the fundamental graph. Every edge of U stays in a
single true block. Indeed in each realisation the sum over edges of
the outsider block index minus the winner block index is determined
by the degrees. It is zero in E, and each term is nonnegative in
every realisation. This is [the no-crossing identity](../general/SEAL.md#2-send-the-partition-in-linear-bits-without-its-order).
Number terminal blocks after every closed block. We need no forest
condition. U contains E, and a decoder path in U may mix edges of
different realisations.

For any target y and proposed batch threshold v, let S be the
component of y in U. It stays inside y's block. Write s for the
date of that block, u for the true retirement threshold, and L
for the largest earlier negative batch threshold, default zero.
The true advice guarantees

    L ≤ slot(y) < s < u.

The decoder does not know these quantities. Every attempt before
retirement has v ≤ L. At retirement the pretest slot(y) < v−1
is true and has conditional probability below δ. The decoder must
recognise the latter attempt without ever forcing an earlier one.

## When to force a yes

**First experiment.** Mark all targets and all residual sources
in two masks. Force when S contains a trigger of date below v,
or a marked source already retired at threshold at most v.
Either condition gives s < v. The chosen path guarantees success
at retirement.

**Second experiment.** Choose one crossing witness per qualifying
target, and colour the blocks red or blue independently with fair
coins. Keep targets in red blocks whose witness outsiders are in
blue blocks. Some colouring retains at least a quarter by averaging
because the endpoints belong to distinct blocks. Send only the
retained target mask and the mask of their witness outsiders.

Force when any winner in S touches any marked outsider whose slot
is already certified below v. Every such edge crosses by colour,
even without knowing the colours. The closing invariant gives

    s ≤ slot(z) < v

because z was inserted after the red trigger. This shows safety
even if the chosen z was intended for another target. The original
witness works at retirement. The colours and the crossing edges
never have to be described.

**Third experiment.** In each block choose the split h that
maximises the number of qualifying targets. Send target and
source masks. Force when S contains any marked source z with
slot already certified below v. Then

    L ≤ h ≤ slot(z) < v.

This rules out all earlier attempts. In particular we need no
inequality between slot(y) and slot(z). We use the residual promise
only after recognising the batch. The split is not transmitted.
A sweep over intervals [L,slot(z)] for eligible paths finds the
best overlap by free computation on the encoder side.

## Cost

Write C for the qualifying count in one experiment, P for the
retained count, E also for the internal edge count. We have
C ≤ 4P and E ≤ 2^18 P. Use two masks at rate p = 2^(−c) and one
geometric degree per label with mass (1−p)p^degree. The total
degree is 2E. With patches, defaults cost at most 8pV ≤ 2n,
leaving the usual slack for the basis and headers. In units of c
bits the variable cost is J + 2P + 2E, even allowing J patch bits.
Allow an extra P units of slack. The causal likelihood argument of
[rollback](ROLLBACK.md#predict-precisely-the-residuals) and the
unchanged final weighted search give, now taking expectations,

    2^20 P ≤ 8n + J + 3P + 2E,
    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

If 2^16(R+T) > n these imply 2^14 n < D and 2^20 C < D.
Sum the three upper bounds. Treating the experiments separately
means their advice costs never accumulate in one likelihood.
As before the implication on record priors is conditional on failure
of the O(n H log₂(2H)) route. Long paths with no such shortcuts
remain possible. The general comparison bound is unchanged.

[Lean](../../LinearMatroid/CrossingReport.lean) proves safety and
completeness of the possible-edge union, the colour and split
implications, and the numerical elimination. [Tests](../../scripts/check_crossing_report.py)
enumerate degree realisations and replay complete synthetic batch
histories on 5,000 random ordered graphs. They check every firing in the trigger, earlier-residual,
crossing and split cases, including attempts before retirement.
The schedules test deterministic implications, not the posterior
law or asymptotic cost. The probability and coding proofs are written.
