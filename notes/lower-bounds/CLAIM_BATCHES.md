# Predicting with no additive error for short certificates

Fix an n-element matroid, a transcript P of p comparisons, and d ≥ 1.
Minimise with public tie breaking. On the actual input let h count labels
whose membership in the greedy basis cannot be proved from P and at most
d more true comparisons. We know neither h nor the proofs.

**Theorem.** In expected

    O(n log₂(2+p/n) + n d⁴ log₂²(2+d))

additional comparisons we can predict membership with at most h expected
mistakes and at most 4h/3 mistakes on every run. The output is a mask.
The guarantees hold separately for each input. Uncharged computation
includes exponential searches.

In particular the *same* algorithm gives the exact answer when h = 0
and an error bound proportional to h even when h is sublinear.
[Path halving](PATH_HALVING.md) with weighted skips had an additive εn
term and a separate promise algorithm.

## Why restart?

A short proof may be hard to find, but it protects its label against
a wrong answer in a successful trial. We can therefore focus search
on orders with lots of short proofs. There is a trap here. An order
with few proofs today might have proofs for **every** remaining label
tomorrow. We expire the decision to ignore an order after resolving
one eighth of the targets. Rebuilding the search is affordable because
we can forget the resolved coordinates.

## Trial interface

Use [redirection](REDIRECT.md#redirecting-arbitrary-certificates) to
enumerate claims of size at most d for each label x. A loss requires
all endpoints cheaper than x, a win all dearer. A blank means neither
family has a satisfied claim. Already settled labels may simply be
answered before starting. For opposite claims some win endpoint
precedes or equals some loss endpoint in P.

Prepare [path halving](PATH_HALVING.md#what-the-search-needs) once on
P. In a pool of records proposing one sign at x, each with a claim
for that sign, use its trial at cost O(d²).

* Failure eliminates at least 1/(4d²) of this pool by refuting
  their proposed claims. A record proposing only true claims survives.
* Success blocks **every original opposite claim** at x, including
  claims absent from the current records. The answer can therefore be
  wrong only at an actual blank.

This last property is essential. In particular a success need not prove
the proposed membership. Use the original P throughout for defining
claims and blanks, even as we learn more comparisons.

## One stage

Start with m > 0 remaining targets. For every order extending P, form
its [canonical record](CHAIN_CLAIMS.md) on just these targets. Record a
blank where necessary. Otherwise record the sign and the claim minimising
the sum of endpoint prices over its whole sign family. For losses use
prices 2^rank starting with the cheapest, for wins reverse the order.
Use sets of endpoints. A satisfied claim beats every unsatisfied one
of that sign because a single bad endpoint costs more than all good
endpoints together. Deduplicate the resulting records.

Keep records with at least m/4 nonblanks. Until we retire ⌈m/8⌉ targets
or run out of records, do the following.

1. Pick a remaining target and sign occurring together most often.
   Each surviving record still has at least m/8 nonblanks on live
   targets. Among at most 2m signed targets some choice covers at
   least 1/16 of the records.
2. Run the trial on that subpool. On failure delete the refuted
   records, losing at least 1/(64d²) of the stage population.
   On success output that sign and retire the target.

After enough retirements start a fresh stage on the remaining targets.
If the records run out **before** then, fill every remaining position
by a fair bit and finish. A single shared coin suffices.

## Errors

Every completed stage charges mistakes only to its own retired blanks.
If the last stage runs out early, the true projected record must have
been discarded at its start. Thus more than 3m/4 of its targets are
blank. Even counting every prediction in this stage as wrong costs
at most 4/3 times its blanks. If t < m/8 targets have been retired
in this stage, the conditional expected error is at most

    t + (m−t)/2 < 9m/16.

This leaves slack even if every earlier retirement in the stage was
wrong. The expectation uses only the final coin, conditional on all
preparation and trials.

## Paying for restarts

The number of projected records is at most

    N(m) = 3^m binom(n+dm,dm)².

Indeed record the signs including blanks and two endpoint multiplicity
histograms, one per sign, each with total at most dm. Two distinct
records with these data would contradict separate minimisation evaluated
in the first order. Each changed claim would increase cost, while the
histograms force equal totals. The endpoints still range over **all n**
labels.

A stage has O(1 + d² log₂ N(m)) failures. There are O(log(2+d))
stages with m ≥ n/d because m shrinks by a factor at most 7/8.
Each has log₂ N(m) = O(n log₂(2+d)) by choosing the n side of the
binomial coefficient. For smaller stages choose the dm side, giving

    log₂ N(m) = O(dm log₂(en/(dm))).

In each range n/2^(j+1) < dm ≤ n/2^j there are at most six stages.
Summing O(n(j+1)/2^j) over j ≥ 0 costs O(n). There are at most n
successes. Multiplying the trial count by O(d²) and adding the
one-time preparation gives the theorem.

## Exact recovery

Take L of order H log₂(2H), H = 1 + log* n, from
[the general solver](../general/FUTURE_TREES.md). Use
[adaptive repair](../repair/SAMPLE_POTENTIAL.md) on the mask. Since
its actual error is at most 4h/3, the extra expected cost is

    O(n + hL (1 + log₂ min(L,n/h))),

with zero variable term for h = 0. For substitution one can replace
1 by 2 in the parentheses to make the charge increasing. The repair
does not require h. Thus for fixed d and p = O(n), we get exact
expected linear comparisons whenever h = O(n/(L log₂(2L))). This
condition applies to a single preparation on the original instance.
No short-proof hypothesis on its minors is needed. We do not know
how to obtain such a preparation for every matroid.

## Checks

[Lean](../../LinearMatroid/ClaimBatches.lean) checks the double count,
density after retirements, failure contraction, both error inequalities
and a geometric charging inequality. The latter charges m(C+i) at
stage i under 7/8 contraction, an alternative for fixed d since
every nonzero successor has at least half the previous size,
so log₂(n/m) ≤ i when starting with n targets. The record enumeration, path preprocessing and
end-to-end bound above are written arguments.
[Small chain tests](../../scripts/check_chain_claims.py) exercise
the restart logic with the simpler chain trials, including passes
when the true record is missing.
