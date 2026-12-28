# A superlinear lower bound for algorithms combining local optima

**Question.** Could one choose many overlapping small subproblems, solve
each exactly, then infer the global answer by clever reasoning about all
their answers? The [direct-rejection bound](COVERS.md) leaves this open.
Here is a proposed stronger result. The restriction that matters is
*what information flows out of a subproblem*. No priority claim is intended.

## Model and theorem

Fix a known binary matroid M with n = 2r elements and rank r. We want
the minimum basis B for an unknown strict order. A client has unrestricted
free computation, including the full unweighted representation. Its only
source of weight information is the following query.

* Choose M or its dual and restrict to any set of at most r+1 elements.
  Ask for the **unordered exact optimum basis**, in either weight direction.
* In the evolving version one may first delete already certified
  nonmembers and contract already certified members, or do the corresponding
  dual operations. Then restrict to at most r+1 elements. The certificates
  concern B, independently of the query's choice of weight direction.
* The client can choose its next query adaptively and infer anything
  logically implied by the answers. No direct weight comparisons, timing,
  internal comparison transcripts or other side channels are available.
  A certificate must be correct on every input compatible with the answers.

The task is feasible even without evolving minors. Query every circuit
of M, each of size at most r+1. The unique omitted element is its maximum.
An element is outside B exactly when some circuit has it as maximum.
Thus the bound below is not a consequence of an impossible interface.

**Claim.** On a family of binary matroids admitting two disjoint bases,
even certifying the membership status of any fixed positive fraction of
the elements requires the following worst-case expected costs. The client
may choose which elements to certify and may use Las Vegas randomisation.

| Allowed queries | Informative calls | Total domain sizes |
| --- | ---: | ---: |
| Original primal and dual restrictions | Ω(√n) | Ω(n^{3/2}) |
| Also restrictions after certified minor operations | Ω(log n) | Ω(n log n) |

These last bounds also hold for **actual comparisons** in the following
implementation model. Each call uses a self-contained comparison solver
correct for every ordering of that local instance. Its choice may depend
on the unweighted instance and history, but it must solve the local
problem from scratch, without promises on the order or cached comparisons.
Only the unordered answer goes back to the client. The proof below uses
an input-by-input comparison lower bound inside each such call. For a
shared implementation with cached answers or comparisons we claim only
the participation bounds, provided the client still has the stated
interface. An oracle query itself is not charged n comparisons by fiat.

## Hard family and a distribution

Use [the binary family in COVERS.md](COVERS.md). In both polarities every
circuit has size at least g = Ω(n), and sets of size at most r+1 have
nullity at most b = O(√n), adding one to the half-size bound.
The order is fixed by independent fair signs on distinct magnitudes
1 through n. In fact one can give the magnitudes to the client for free
for the purpose of the query lower bound. Let H be the negative set.

Write F = |H △ B|. Greedy takes r_M(H) items from H, so

    F = |H| + r − 2 r_M(H) ≤ | |H| − r | + 2b.

For |H| ≤ r use the nullity bound directly, and otherwise apply it to
any r-subset of H. Thus f = E[F] ≤ √n/2 + 2b by the binomial variance.
The answer predicts almost every sign. We do not condition on balance,
which would destroy the independence needed below.

## A sign simulation for a single query

For a query of nullity q, taking the complement turns the answer into
a maximum basis of a rank-q local dual, reversing order if necessary.
This is the dual **of the query matroid**. Its representation is free.

Process the labels in decreasing magnitude. Maintain an independent set
of selected positive elements. Skip any label already spanned by that
set, without inspecting its sign. Otherwise read its sign and select it
if positive. Remember the inspected negative items. Stop at rank q or
at the end of the scan. Complete greedily with the inspected negative
items in increasing magnitude.

This exactly implements greedy. All positive items precede the negatives,
and anything skipped was already spanned by selected positives and stays
spanned. Reversing the order just exchanges the roles of signs.

Cache signs across calls in this **analysis simulator**, even though the
client does not see them. Conditional on every previous probe and choice,
any unread sign is fair. Each fresh probe has probability 1/2 of using
one unit of the q available rank. Previously known positives can use
rank for free. Hence the conditional expected number of fresh probes is
at most 2q. Formally sum the success indicators over the at most n
possible probe positions, taking the indicator to be zero after stopping.
The simulator reveals only the requested basis to the client.

## All logical deductions, not just local rejections

At any stopping point determined by the simulation, let R count signs
read so far and D count all statuses the client has certified, including
those it will use to take minors. For every still-unread position, the
client's prediction, if made, is fixed given the simulator history, and
the sign is still fair. Since the prediction is a correct status in B,
each such position contributes 1/2 in conditional expectation to F.
Consequently

    E[D] ≤ E[R] + 2f.                                      (1)

One can take D to include *every* logically forced status in the current
transcript. This set is monotone under further answers. The simulator
may know strictly more than the client. Equation (1) only uses its
unread signs. It also holds for histories frozen after a stopping rule.

A query with a unique basis is determined by the matroid and may be
simulated for free. Count only calls with at least two possible bases
in the unweighted query. Every counted call contains a circuit of size
at least two. In the original model that circuit has size at least g,
so the local component bound forces at least g−1 actual comparisons in a
self-contained solver on **every** input. A circuit lies in one component.

## Original restrictions

For Q counted calls, E[R] ≤ 2b E[Q] by summing the conditional bound over
call indices that are reached. If E[Q] is infinite the lower bound is
automatic. A client certifying δn statuses on every input, for fixed
δ > 0, therefore has

    E[Q] ≥ (δn − 2f)/(2b) = Ω(√n).

Multiply by the cost per call. This argument also covers nonadaptive
families and does not assume a particular method of combining answers.

## Evolving certified minors

Stop as soon as D ≥ min(δn,g/2). This threshold is Ω(n). Before stopping,
at most D < g/2 original elements have been contracted in the polarity of
the next query. Write C for those elements, A for the domain and ν for
nullity in that polarity. Deletions outside A do not affect its rank.

    q = ν(A ∪ C) − ν(C) ≤ b + D.

Every set of size less than g−D in the minor is independent because its
union with C was independent. Thus each counted call before stopping,
including the one that crosses the threshold, costs at least g/2−1
comparisons and uses at least g/2 elements.

Freeze R and D after stopping. After t counted calls write a_t = E[R_t].
Using the sign simulation followed by (1),

    a_{t+1} ≤ a_t + 2b + 2 E[D_t] ≤ 3a_t + 2b + 4f,
    a_t + b + 2f ≤ 3^t (b + 2f).

At t = ⌊(log₃ n)/4⌋ we have E[D_t] = O(n^{3/4}). By Markov's inequality
the chance of having stopped by then is O(n^{-1/4}). We thus need
Ω(log n) expected counted calls before stopping, proving both bounds.
For random clients condition on their independent coins, then average.
There is some fixed order attaining at least the distributional mean.

## What this tells us

The obstruction holds even with unlimited reasoning about exact basis
answers. It is evaded by the [single global pivot](../heaps/UPPER.md), which learns
the identities of the lighter half directly. Other ways out include a
larger query, sharing the internal order information, or using weighted
side information not determined by the returned set. A soft algorithm
returning the exact optimum plus extra weight-dependent information is
not automatically covered. A rule computable from the exact answer and
independent coins is covered.

[SignProbe.lean](../../LinearMatroid/SignProbe.lean) checks a fair binary probe
tree bound by summing over equal-length bit strings, and the arithmetic
of the growth recurrence. The mapping from matroid queries to probe trees,
the conditional expectation argument and the hard family are written
proofs, outside that formalisation.
