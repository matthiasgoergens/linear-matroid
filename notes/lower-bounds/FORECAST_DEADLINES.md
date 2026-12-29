# What deadlines cost on a single sorted chain

Can we save the log H factor in [future trees](../general/FUTURE_TREES.md)
by improving just the simultaneous search for forecast comparisons?
There is a sharp obstacle even if we give every round the **same**
sorted chain and let each plan use each label only once.

There are n unknown labels, H rounds and a public sorted chain.
At the start of a round each plan can request a comparison of each
label with one chain member, or leave that label blank. Plans are
public rules using the transcript so far. We charge a miss if the
reply is still undetermined at the end of that round. Even a
comparison made one round later cannot cancel it. All comparisons,
including between unknown labels, are allowed at any time.

For a signed request the plan also predicts the direction. Require
at most k misses for **each** plan whose predictions are all true.
Certification uses the public comparisons alone. The algorithm is
never told which plans work. Unsigned requests require coverage
regardless of direction.

**Sparse theorem.** For H ≥ 2 and 1 ≤ c ≤ log₂ H, consider menus
of at most 2^(4cn) plans using each label at most once per plan.
The worst-case cost of guaranteeing k = ⌊n/4⌋ misses is

    Θ(n H c).

For the lower bound take n ≥ H^H. The chain can have fewer than n
members. The lower bound works even with signed requests and holds
in expectation on a fixed distribution for algorithms guaranteeing
simultaneous coverage on every run. The upper bound works even for
unsigned requests and changing chains.

In particular the n log H description budget and nH visits of the
general proof can really cost nH log H in this abstraction. With
only O(n) bits and sparse requests the cost drops to O(nH).
A dense unsigned example below needs nH log H with just H−1 plans.

## Upper bound by charging only active records

Start with mass one split uniformly between at most 2^C plans.
On each label visit run b weighted median probes on **nonblank**
requests, as in the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma).
For active mass A this leaves mass at most A/2^b unresolved.
Halve every active weight, then multiply the unresolved ones by
1+2^b. Leave blanks alone. The new active mass is at most
A/2 + (2^b/2)(A/2^b) = A, so total mass never increases.

A plan active R times with D misses has final mass at least
2^(bD−R−C). Thus bD ≤ R+C simultaneously. This also works
for branching plans that pay for their choices from their own mass,
using negative log path probability for C. With R ≤ n take
b = ⌈4(1+4c)⌉. This proves the upper bound, including for small n
by integrality. The use of active mass is important when H is large.

## A price for each deadline

Put B = 2^⌊c⌋. Use B^H−1 chain members separating B^H slots,
indexed by words of H base-B digits in lexicographic order. Give
each unknown label any one of these slots independently. Within
a slot use public label order. This defines B^(Hn) strict orders
without any randomness in tie breaking.

Number rounds and digits from zero. A plan names one common round
and independently chooses blank or (a,side) for each label, where
a is a base-B digit. It is silent outside that round.

At each round and each label, use the **longest currently fixed
prefix**, regardless of the round number. Offer the next digit,
leaving fully determined labels blank. This still uses only public
information. In its named round a plan asks for support for the
next digit being ≥ a or ≤ a according to the side. Under the fixed
prefix this is a single comparison to a chain member, or a tautology
settled for free.

For any one input and one round, suppose more than k
labels fail to extend their prefixes while still unfinished. Each
has two possible values for its next digit after the round. Choose
the actual digit a and the side excluding one of the other values.
These true comparisons are unresolved. The plan for this common
round combining these choices, with blanks elsewhere, witnesses a
violation. In particular it has no false predictions.

Hence each round leaves at most k unfinished labels without progress.
At the end at most Hk digits in total are missing. For any fixed
terminal transcript, the fixed prefixes and lengths are public, so
at most B^(Hk) inputs have that transcript. The family fits because
log₂ H ≤ n and log₂(1+2B) ≤ c+2. Thus a worst-case binary decision
tree has depth at least

    (n−k) H log₂ B.

For the uniform input law the same lower bound on mean depth follows
from prefix coding. Alternatively fewer than 2^(t+1) transcripts
have length at most t, giving the same order by counting. Fix coins
before this argument and average for the randomised statement.
The public rules use comparisons as they occur and give no external
feedback. The witnessing plan may depend on the run. A guarantee
only in expectation for each separately fixed plan is different.

For c = log₂ H there is also a variant with independent
rounds per label. The plan names a round i separately for each
nonblank label. Offer digit i in round i if the first i digits are
already fixed and leave it blank otherwise. Every label ambiguous at the
end must have missed some deadline, since otherwise induction fixes
one more digit each round. One plan can combine these first failures
across labels. Thus at most k labels are ambiguous. This is the
variant formalised in Lean. Its menu fits since 1+2H² ≤ H⁴.

## Dense unsigned forecasts

Take B = H. Use the longest fixed prefix rule with **one unsigned
plan per boundary** 1,…,H−1. In every round plan j requests the
cut at j in each unfinished label's current digit. If that digit
remains undetermined, at least one plan missed there. Thus there
are at most (H−1)k such visits over all rounds. The terminal
transcript leaves at most that many digits unknown. The same
count gives depth at least

    (nH − (H−1)k) log₂ H.

Ordinary binary searches match this order. This extension counts
missed visits, including repeated misses on a label. It uses
unsigned requests essentially in the proof.

## Consequence for matroid optimisation

The lower bound has no matroid requirement. In particular the plans
for different labels need not come from a common fundamental graph,
and we have required every true plan to receive timely certificates.
The actual optimiser only needs one usable public split. It can also
afford an unresolved crossing if another endpoint pays for it.
These distinctions matter. Merely reducing the number of appearances
of each label in the hidden plan to one, while keeping the current
description budget, cannot by itself save the logarithm in a general
simultaneous row lemma. The sparse upper bound suggests reducing
both the number of appearances and the description cost together.

[Lean](../../LinearMatroid/ForecastDeadlines.lean) proves the
independent-round induction, common-round stalled digit lemma,
simultaneous ambiguity bound, decoding
and fast-transcript count for an abstract digit game. It also checks
the per-label progress ledger and the sparse mass inequalities.
The chain realisation, compressed common-round menu, dense variant
and asymptotic estimates above are written arguments.

[Choosing one listed split](PLANTED_SPLIT.md) gives a separate
obstruction without deadlines or simultaneous coverage, even on a
single graphic matroid. It requires using the listed reference.

[Signed posterior searches](../prices/SIGNED_MEDIAN.md) give O(nH)
comparisons at linear description cost even for dense signed plans
when bounding the expected maximum number of misses. The dense
unsigned lower bound survives this relaxation.
