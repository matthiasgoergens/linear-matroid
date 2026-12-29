# Half a sorted sample gives reliable unit comparisons

[Reserve splitting](RESERVE_SPLIT.md) also certifies individual local
memberships and replaces sorting by one auxiliary matroid optimum.

Suppose A and B are proposed minimum bases at exchange distance d.
We know the increasing order of just m labels Y = (y₁,…,yₘ) in A−B.
Break ties publicly. Before asking anything else we can specify
**at least ⌈m/2⌉ comparisons**, each of a different x in X = B−A
with an anchor yᵢ (anchors may repeat). For every completion with
minimum basis G, simultaneously,

    # replies x cheaper than its anchor ≤ |G−A|,
    # replies x dearer than its anchor ≤ |G−B|.

Thus any subset of the replies can be used to charge mistakes. The
guarantee concerns counts. We need not identify which labels are wrong.

This resolves the [unit packing question](PROBE_PACKING.md), including
arbitrarily sparse samples. The idea is to invent two hypothetical
orders that disagree by one anchor on exactly the labels to test.
The first order must make all those labels win one greedy scan and
the second must make them lose another. We find both by iteration.

## Two scans

Contract A ∩ B and restrict to the symmetric difference. By
[local completion](LOCAL_LIST.md#the-best-completion-of-a-local-order)
neither error increases. Now X and Y ∪ Z are disjoint bases of M,
where Z consists of the other labels of A−B.

In a hypothetical order u, each x follows exactly uₓ anchors,
0 ≤ uₓ ≤ m. Break ties within each slot in fixed label order.

* W(u) is the set of x winning in M/Z. Write f(u) = |W(u)|.
* H(u) is the set of x losing in the restriction to X ∪ Y.
  Write g(u) = |H(u)|.

Putting Z first helps A and putting it last helps B. So for the true
slots s, f(s) and g(s) lower bound the respective errors. Order within
a slot cannot change the counts, since its total rank increment is fixed.
Every anchor winning after contraction wins without it. There are
m−f(u) of the former and g(u) of the latter, so f(u)+g(u) ≥ m.

Recall the [two counting inequalities](FRACTIONAL_PROBES.md#the-two-counting-inequalities)
for arbitrary u and s.

    f(s) ≥ |{x in W(u) with sₓ ≤ uₓ}|,
    g(s) ≥ |{x in H(u) with sₓ ≥ uₓ}|.

For the first, keep the indicated outsiders and the winning anchors
from s. Scan them in u order in M/Z. Each outsider won against a
superset of its predecessors. Each retained anchor faces only labels
preceding it in s, where it won. Thus the retained set is independent
and has size at most m, including m−f(s) anchors. For the second,
reverse the order in the dual of the restriction. Now H gives the
winning outsiders and Y is again a basis.

## Move winners right and losers left

Start all slots at zero. Repeat the following two hypothetical scans.

    v = u + indicator(W(u))
    next = v − indicator(H(v))
    if next == u, stop
    u = next

The first map stays in bounds since Y spans M/Z. The second does
too since X is independent in the restriction.

Both maps are monotone in the coordinatewise order. Indeed, when a
coordinate increases, even a one-slot change absorbs any change of
its indicator. At an unchanged coordinate, moving others later only
removes predecessors, so a win persists by diminishing returns.
That is exactly the direction needed for adding a win or subtracting
a loss.

Consequently the composite F takes zero to a weakly larger vector
and the iteration keeps increasing. Each change spends at least one
of md available increments. This costs O((md+1)(d+m)) rank queries
and zero new weight comparisons.

At termination W(u) = H(v) = J. For each x in J ask whether x is
cheaper than y with index vₓ = uₓ+1. A yes means sₓ ≤ uₓ and a no
means sₓ ≥ vₓ. Apply the first counting inequality at u and the
second at v. This proves both error guarantees. Finally v ≥ u gives
g(v) ≥ g(u) by the second inequality, so

    m ≤ f(u)+g(u) ≤ f(u)+g(v) = 2|J|.

One can also increment any single x in W(u) outside H(v). Indeed
u ≤ F(u) is invariant since u ≤ u' ≤ F(u) ≤ F(u'). Both schedules
stay below every z with F(z) ≤ z by induction. They therefore end at
the same least fixed point. The same proof allows any nonempty
subset of the eligible increments in each round.

Even fixed points unreachable from zero give the **same batch size**.
Let u be the least fixed point and z any other one. Since u ≤ z,
the first counting inequality gives f(z) ≤ f(u). But push(u) ≤ push(z)
by monotonicity, so the second gives g(push(u)) ≤ g(push(z)).
At a fixed point the pushed loss count equals the original win count.
This gives the reverse inequality. Changing the starting point alone
cannot improve the size guarantee.

## Sharpness

Take the uniform matroid of rank m on Y ∪ X with both sides of size m.
Even allowing repeated outsiders cannot help. Putting x alone before
all anchors and the other outsiders last gives just one mistake for A.

Suppose t positive unit probes use smallest and largest anchor indices
i and j. Put each queried outsider immediately before its requested
anchor and the unqueried outsiders last. All t answers charge A, so
all t queried outsiders must win. The last occupies position j−1+t,
giving j−1+t ≤ m. Now put the unqueried outsiders first and each
queried outsider just after its anchor. All t must lose. The first
has m−t+i predecessors, so i ≥ t. Combining gives 2t ≤ m+1.

For d > m pad with d−m independent parallel pairs, one label per
side. No extra outsider can be tested, since putting core X first,
then Y, then the padding favouring B makes B optimal while every
extra outsider follows every anchor. For the two orders above favour
the candidate being charged in each padding pair.

## Buckets and menus

For [ordered buckets](BUCKET_PROBES.md#what-the-boundaries-can-tell-us)
use slots 0 through b−1, anchors first on ties for W and last for H.
The endpoint and persistence arguments still apply. The same counting
inequalities hold with these tie conventions. Replace m in the width
inequality by δ = minᵤ(f(u)+g(u)). We get **⌈δ/2⌉ or more distinct
outsiders** to test against bucket boundaries. Summing both constraints
at a minimiser upper bounds even fractional mass by δ.

The [menu algorithm](FRACTIONAL_PROBES.md) can therefore use unit
charges throughout. Its asymptotic bound is unchanged. Producing
a sufficiently small menu containing a good prediction for arbitrary
matroids remains open.

## Verification scope

[Lean](../../LinearMatroid/StableProbes.lean) proves persistence from
shrinking predecessor sets, the monotone iteration with its budget,
the least fixed point, partial update schedules, invariance of batch
size, both charge bounds and the packing size given
the scan hypotheses. It also checks the final sharpness arithmetic.
[Earlier Lean lemmas](../../LinearMatroid/FractionalProbes.lean) cover
the rank arguments for joint independence and width. The concrete
minor, dual and order instantiations and
uniform adversarial orders are written arguments.

[Finite tests](../../scripts/check_stable_probes.py) compare the
simultaneous iteration with every reachable single-coordinate schedule
on 797 scan table pairs from binary matroids and Vámos. They check both
charges on all 339,338 slot scenarios across these tables.
They also check size invariance across 3,896 fixed points.
