# A hidden deletion shared by many short proofs

[Charging failed tests](TRACE_ERASURE.md) allows adaptive rows
under a hidden common deletion and measures overlap on the visits
actually made.

[Hidden peeling](HIDDEN_PEEL.md) gives each target a bounded number
of private exceptions. Here **one unknown set of exceptions may be
linear in size**. It may consist entirely of winners. We need a
restriction on the shapes of the proofs. We can pay for different
guesses of the set by limiting how many guesses we make.

Fix d,b ≥ 1 and 0 < ε < 1. Minimise with a strict order on n labels.
Give each x at most b known chains in the comparison transcript P.
They can differ completely between targets. Also give O(n) public
blocks of total length at most Dn for a fixed D ≥ 1. Arbitrary
unweighted work is free.

For a common Z, credit x outside Z if some cocircuit through x is
covered by the union of

* Z and the known inclusive upset of x,
* the upsets of at most one **dearer** key from each of x's chains,
* at most d blocks consisting entirely of **dearer** labels.

Use original reachability in P. Even labels in Z can serve as keys.
With singleton chains or blocks we can just test individual elements.
The chains have no incidence bound. For example, if the entire
downset of each label has size at most D, take the n upsets as
blocks. This recovers arbitrary short proofs after deleting Z by
[redirection](REDIRECT.md). The same works for linearly many
comparable pairs. We do not know how to remove the overlap condition
for arbitrary P.

**Theorem.** For some constant λ > 0 depending only on d,D,ε, let
g be the maximum number of credits for any |Z| ≤ λn. In expected
O_{b,d,D,ε}(n) additional comparisons we can predict a set W with

    |W| ≥ g − εn,                |W − G| ≤ εn

on every run, where G is the true optimum. This is a size guarantee.
The algorithm need not find the original witnesses or even cover the
same targets. It receives neither Z nor g. A positive linear g in
expectation at sufficiently small ε on two supplied bases suffices
by [shared padding](../structure/SHARED_PADDING.md).

## One round with many possible erasures

Learn all block minima by scanning. Use claims specifying the choices
in the three bullets, with the rank test that x raises rank outside
their union. For this test ignore the requirement about prices.
Discard impossible tests involving x itself as a required dearer key.

At the start of a round omit targets already predicted. At each other
target forbid every block that previously failed there. We want
one common Z and one claim for each of many distinct targets. Require
the chain tests to pass. The blocks will be tested **after** selection.

Suppose the maximum number of targets attainable under these rules
is a. We can attain at least a − εn/2 in linear comparisons.

To see this, enumerate records specifying Z, the targets and one
claim per target. For each possible order extending P, each Z and
target mask, include the record minimising the sum of endpoint costs
separately at each target among chain-passing choices, if feasible.
Cost is a power of two with cheaper keys getting strictly larger
powers. Count only chain endpoints, deduplicate them and resolve
equal endpoint sets by public tie breaking, including block choices.
The [histogram argument](CHAIN_CLAIMS.md#how-to-count-the-possibilities)
gives at most 4ⁿ binom(n+bn,n) records. Indeed equal summed endpoint
multiplicities give equal total costs in the first order. A different
endpoint set at any target would cost strictly more there, even if
it fails there, since one cheaper-than-target key costs more than
all the dearer keys together. Use a fixed assignment to chains for
each chosen endpoint set. Thus the full list has at most 2^(cn)
members for a constant c. It includes a record attaining a.

Give each record weight one. Choose a power of two F ≥ 2 with
log₂ F ≥ 2(c+b)/ε. Visit each target-chain pair once as follows.

1. Let w be current total weight. If the records requesting this
   chain here have mass less than w/F, flag all those requests
   without a comparison.
2. Otherwise take the first requested key in increasing order where
   cumulative requesting mass reaches w/F. Compare it with x. If
   cheaper, discard all records requesting that key or an earlier
   one and retry this pair. If dearer, certify all requests at or
   after it and flag the strictly earlier requests here.
3. On finishing this pair multiply the flagged records' weights by F.

Every retry shrinks total weight by a factor at most 1−1/F. Each
completed pair increases it by at most two. A fully valid record
survives, so there are O_{b,ε}(n) retries. Every final survivor has
at most (c+b)n/log₂ F flags since each flag multiplies
its weight by F and total weight is at most 2^((c+b)n). Pick a surviving
record with the most targets and drop targets with any flag in it.
This proves the round guarantee. The use of **increased** weight is
important. A good record can be repeatedly unlucky in the quantile
tests and we want to bound that number even for one such record.

## Change the erasure between rounds

Set q = ε/(4D), t = ceil(q^(−d)), R = ceil(2t/ε) and λ = ε/(4R).
Run R rounds. Visit each target selected by the round procedure,
testing all its chosen blocks. Forbid the failed blocks there from
now on. Predict the target as soon as all pass or it has had t visits.

A truly passing witness never uses a failed block at its target.
Thus at each round a ≥ g − |W| using even the final W on the right.
The total number of visits is at least R(g−|W|−εn/2) and at most
nt. This gives the size guarantee.

Fix the whole execution. In a thought experiment delete the union
of the R chosen erasures, then mark each block independently with
probability q and delete its members. The expected deleted size is
at most Rλn + qDn ≤ εn/2.

Call a predicted target hit if on some visit every failed block
of that visit is marked. The failed lists at a target are disjoint,
so even a timeout has hit probability at least
1−(1−q^d)^t ≥ 1−exp(−1) > 1/2. A visit without failures gives a
certain hit. Every hit surviving deletion wins in the restriction.
Its chain tests passed and every earlier label in its rank witness
has been deleted, including the relevant part of that round's Z.

For **each** mark outcome, hit losers still present number at most
the deleted winners by rank monotonicity and persistence. Hit losers
deleted cost at most the deleted losers. Hence at most the deleted
size many hit losers in total. Taking expectations proves the error
bound without any independence between a hit and its target surviving.

## Why a common set changes the test

Take two binary bases [I | A] with block sizes m,k, where k = ceil(√m),

    A = [ I    B    ]   = [ I  0 ] [ I  B ] .
        [ C   I+CB  ]     [ C  I ] [ 0  I ]

Choose independent fair bits for B and C. Use an empty transcript
and singleton blocks. Delete the last k columns of A. Each of the
first m units now has only its corresponding A column as competitor
in its fundamental row. All m earn credit if the units come first.

With high probability neither polarity has even one ordinary
bounded-length proof, even after bounded private deletions. Indeed
a row combination with coefficients (u,v) has A part
(u+vC, (u+vC)B+v). For fixed nonzero v the first part is uniform
on m bits. For v zero and u nonzero the second is uniform on k bits.
A union bound over polynomially many coefficient vectors of any
fixed bounded weight rules out bounded cocircuits. Apply the same
argument to A transposed, swapping B and C transposed, for circuits.
At empty P a bounded proof with bounded private deletions would
give such a bounded support. This separates witness tests on the
given transcript and makes no claim about hardness of this family.

[Lean](../../LinearMatroid/CommonErasure.lean) checks the flag and retry
bounds from the weight updates, visit arithmetic, avoidance of failed blocks, rank promotion and the
last accounting inequality. The record search, counting and probability
arguments are written proofs. See also the [rank charge](../../LinearMatroid/ConeDeletion.lean).
