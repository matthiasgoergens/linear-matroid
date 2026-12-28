# Which pairs of orders must a randomised algorithm separate?

The [deterministic game](PREFIX_GAME.md) allows an adversary to hand
us any two orders at all. For expected linear matroid optimisation we
can restrict attention to a particular way of making difficult pairs.
Start from a prior, learn something cheaply, then draw **two independent
orders given everything the learner saw**. We only care about learners
that still leave a linear expected difference between the two bases.

There is also room to give a tester an extra report for free. For
example it can first check whether *any* inequality in a public list
of a million inequalities fails. On getting the answer it can choose
its entire subsequent strategy. Only its subsequent comparisons have
to stay inside the allowed set.

## How to predict one report out of a large menu

Fix a prior π on strict orders of n ≥ 1 keys. Each menu entry i gives
a deterministic report Zᵢ of the order. Suppose any list of m ≥ 1
entries fixed in advance can be learned jointly, exactly, for at most

    C k n log₂(2 + mD/n)                                    (1)

expected comparisons under π, with k,D ≥ 1. The algorithm may use
coins. For 0 < ε ≤ 1 there is a deterministic preliminary tree U of
prior expected cost

    O(k n log₂(2 + kD/ε))

such that **every fixed i** has H(Zᵢ | U) ≤ ε bits. Here U also
denotes the observed leaf. Thus each i has a forecast gᵢ(U) with
error probability at most ε. This is an average over leaves for each
entry. An adversary who sees U before choosing i has more power.

Start with an empty list. Append any entry with conditional entropy
above ε given the reports already on the list. Choose from the joint
law alone, before reading the input. If we reach length m, the joint
entropy exceeds mε by the chain rule. It is at most (1) by conditioning
on the independent tape of the joint algorithm and using the prefix
code of its leaves. Thus x = mε/(Ckn) satisfies

    x < log₂(2 + CkD x/ε).

For x ≥ 4, use log₂ x ≤ x/2 to bound x by 2 log₂(2+CkD/ε).
Run the joint algorithm on the final list, fixing a correct tape
of at most average prior cost. The empty list needs no queries.
U determines the list's answers. Conditioning on U can therefore
only decrease the residual entropies on average. Take a most likely
reply at each leaf and use 1 − max p ≤ −log₂ max p ≤ H(p).
As throughout, all input sets are finite and non-comparison work is free.

Examples extending [extrema packing](../adaptive-tests/EXTREMA_PACKING.md)
include k adaptive rounds of the following requests.

* Ask for the [closure](../batches/CLOSURE_SPAN.md) of all true
  comparisons under any specified closure operator. Charge its maximum
  legal length on the actual order. This includes an arbitrary OR of
  directed comparisons at charge one, by making any one listed true
  cell imply all listed cells and ignoring irrelevant cells (put them
  in the closure of the empty set).
* Ask for [capped corrections](../batches/CAPPED_BATCH.md) to auxiliary
  matroid bases at charge Σ(1+tᵢ)², or [exact corrections](../batches/BATCH_CORRECTION.md)
  at charge Σ missesᵢ².

It suffices that the **prior expected total charge** of each entry be
at most kD. The report includes the canonical answers, excluding any
random certificates used to compute them. Run the m programs in
lockstep, batch each kind of request in each round, and use fresh
coins. The [intersection of closures](../batches/DELETION_SPAN.md)
has legal length at most the sum, since each legal step can be
assigned to a closure it escapes. Each individual closure is recovered
by closing the joint spanning set. The pointwise bounds and Jensen
over inputs and rounds give (1). There are just a constant number of
kinds. In particular a program may first make h ordinary adaptive
comparisons for one round of charge at most 2^h by asking for the
bits at every internal node of its tree.

## Hiding a posterior pair from every test

After U, a learner runs another comparison tree of depth at most d,
possibly chosen at random. Its transcript T includes U, its choice
of tree and the path. Draw P,Q independently from π conditional on T.
Equivalently, use the real input for P and resample Q. Both (P,U)
and (Q,U) have the original joint law.

Fix **one rule** assigning an allowed set B to (T,P,Q). It may use
the residual posterior at the leaf. A test chooses an entry i before
seeing U. It wins immediately if the reports differ. Otherwise it
may use U and the common report to run an arbitrary adaptive comparison
tree. It wins if the two paths split and every comparison through the
first split belongs to B. It sees neither the later transcript nor the
realised B. It can know the law of the learner.

**Theorem.** There is one randomised continuation of U of depth at
most d such that simultaneously for every test

    Pr(win) ≤ E |B|/(d+1) + 2ε.                             (2)

With no report the last term vanishes. More generally multiply the
win indicator and |B| by the same preassigned weight w(T,P,Q) in
[0,1] inside their expectations. The learner may depend on this rule.

**Proof.** First fix a distribution of tests. At each U leaf substitute
the forecast for each test's report. This gives a distribution of
ordinary trees. Apply the [ticket compiler](PREFIX_GAME.md) there.
For any two orders at the same final leaf the mass of guessed trees
splitting inside B is at most |B|/(d+1). Indeed for rational masses
take a multiset of size L with those frequencies and threshold
floor(L/(d+1))+1. Depth is at most d. Let L grow by repetition and
take a constant subsequence of compiled trees. Approximate real
masses by rationals. There are finitely many depth-d trees and the
bound holds simultaneously for **every** B at each leaf.

On this pair a real test winning is accounted for by a guessed split
or a wrong forecast on P or Q. Multiply by w and average. Each of
the two error terms costs at most ε because the test index is fixed
independently of the draw and the two marginals are preserved. This
is true even though the compiler used the whole distribution of
tests. Thus against every mixture a pure learner achieves expected
payoff at most 2ε, using payoff w(1_win − |B|/(d+1)).
Finite minimax gives (2). Trees need never repeat a query, and reports
on finite input sets can be identified by their partitions. Including
the learner's tape in T makes the payoff affine in its mixture. ∎

Lean checks the pointwise multiset inequality in
[HintGame.lean](../../LinearMatroid/HintGame.lean), theorem
`hint_budget`, building on the compiled path identity. The entropy,
limiting and minimax arguments here are written proofs.

## An equivalent target for expected linear optimisation

Write G(P) for the greedy minimum basis and L = |G(P) − G(Q)|.
Suppose there are absolute constants C₀, β > 0 and a menu satisfying
(1) with absolute parameters such that for every matroid and prior we
can assign |B| ≤ C₀ n as above. Require the following.

> For every posterior pair from a learner as above with E L > n/384,
> some test wins with probability at least β.

It suffices to consider the particular preliminary tree above with
ε = β/8 and continuations of depth d = ceil(4 C₀ n/β), taking β ≤ 1.
Thus only learners of linear prior expected cost need be considered.
The test may depend on the entire law of the posterior pair.

By (2) there is a learner with E L ≤ n/384. Sample Q at its leaf
and predict G(Q). To pass to worst inputs, let A n bound the prior
expected cost uniformly over priors, with A positive. Minimax on

    misses + comparisons/(384 A)

gives one randomised predictor per matroid with at most n/192 expected
misses and at most 2 A n expected comparisons on every order. For this
game label all leaves, including zero-probability leaves, with rank-sized
predictions and remove repeated comparisons. Now apply [exact repair](../repair/PREDICT.md).

Conversely, given a Las Vegas linear solver, truncate at a constant
multiple of n to have failure probability ≤ 1/2000, and fix a tape
with at most that prior failure probability. Assign P the comparisons
on its truncated path. For **any** coupling with the given marginals,
Pr(G(P) ≠ G(Q)) ≥ E L/n. Except for probability 2/2000 both runs
finish correctly, so different answers force a split inside the
assigned set. This gives β = 1/384 − 2/2000 with no report.

## What a counterexample would have to hide

Suppose the worst expected exact rate R = R(N) through size N is
unbounded. Take the [local record prior](../prediction/LOCAL_RECORD.md)
on n ≤ N labels with price a = Θ(1/R) and η = 0.001. For any experiment
of expected cost c and membership probabilities pₓ before it, we have

    E L = Σₓ E Var(1[x ∈ G] | T)
        ≥ Σₓ pₓ(1−pₓ) − ac/η.

The equality uses independent resampling at the leaf, the inequality
uses total variance and the record's movement bound. Each initial
variance is at least 0.0867 · 0.9133.

Fix k and a menu of the kinds above. Use D = 2^(γR), ε = 2^(−γR)
and d = floor(γ n R). For sufficiently small constant γ > 0 and
large R the training and continuation together have ac/η ≤ 0.01 n.
Thus for **any** allowed-set rule of size at most C₀ n, the learner
in (2) leaves E L ≥ 0.06 n. In particular L > n/32 with probability
at least 0.06 − 1/32. Even conditional on this event every test wins
with probability O(1/R).

There is a local consequence for the **same learner**. At most n/2
labels can have lost more than 0.02 expected variance each. For each
remaining x the event x ∈ G(P) − G(Q) has probability above 0.05.
Even a test designed specifically for this x, told that this event
holds, wins with conditional probability O(1/R). We can put a separate
constant-size list of proposed comparisons per label into B by taking
their union. A win using only one list is also a win using the union.

The missing step is to find a rule and a test exploiting the matroid.
A supply of different answers alone gives no way of locating the
comparisons on which they differ. This reduction changes the pairs
one needs to handle and the information available before searching.
It gives no improved general asymptotic bound yet.

[Interleaving](INTERLEAVED_GAME.md) allows reports between ordinary queries and gives simultaneous guarantees for all surviving pairs under pointwise batch cost bounds.
