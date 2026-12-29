# Five bases turn any profit into a linear margin

[The bounded comparison game](../certificates/PAID_MENU.md) characterises both outcomes and permits hindsight choices among local certificates.

[Testing many candidate bases](../certificates/FLOW_SCREEN.md) gives a sufficient condition using one sorted sample and a final comparison cover.

The [surplus game](SURPLUS_GAME.md) allows a tiny positive expected
gain. Can one insist on a linear gain on **each** successful run?
Yes, even allowing arbitrary deletions before naming winners. The
point is to change the instance so that just one successful certificate
already costs a linear number of comparisons.

## A test on a single rank fraction

Fix h ≥ 1. Use any rank h matroid on 5h labels satisfying

    2|X| ≤ 9r(X)   whenever r(X) < h.                         (1)

Thus every set of more than 9(h−1)/2 labels spans. Every cocircuit
has size at least (h+9)/2. The ground set partitions into five bases,
since |X| ≤ 5r(X) for all X by (1) and the size bound. Use matroid
partition for free and supply the bases to the player if desired.
A union of five bases alone would allow disjoint five-element
parallel classes, where four comparisons already certify a winner.

Minimise with strict prices. After c comparisons name disjoint sets
A,D. Require that **every** member of D wins after deleting A, for
every linear extension of the transcript, including orders of prior
mass zero. All labels may be compared. The gain is

    g = |D| − |A|.

For example, we can delete 99 labels and certify 100 winners in
the remainder. At least one of the 100 wins originally since removing
99 labels creates at most 99 new winners. Its identity can stay hidden.

**Theorem.** The following statements are equivalent, with constants
independent of h.

1. All matroids admit exact Las Vegas optimisation in expected linear
   comparisons on every input.
2. At some fixed t > 0, for every instance (1) and every prior on
   its orders one can achieve E[g − tc] > 0.
3. For some δ > 0 one can always obtain g ≥ δh in expected O(h)
   comparisons on every order of every instance (1). The gain bound
   holds on every terminating run.

There is no prior or random input assumption in statement 3. In
statement 2 one can test the output for free. For each x in D, place
every other retained label except known strict successors before x.
This simultaneous worst case for the predecessors of **one** x is
realisable by putting the complement of its inclusive upset first,
then x. Check whether x raises rank. Diminishing returns gives the
test for every other extension.

## The cost of the first certificate

Write a = |A| and d = |D|. If d > 0, then

    2c ≥ h + 7d − 2a.                                         (2)

Indeed mark the more expensive endpoint of each comparison. At most
c labels are marked, no matter how many inequalities follow by
transitivity. Put all unmarked labels outside A and D first. They
have no incoming comparisons. Their set S has size at least
5h−a−d−c. Greedy still has to take all d targets, so r(S) ≤ h−d.
Apply (1) to S and rearrange. In particular g > 0 costs at least
h/2 comparisons. This also explains the all-extensions requirement.

For 2 ⇒ 3, use finite minimax to obtain a randomised strategy with
E[g−tc] > 0 on every fixed order. There are finitely many trees after
pruning repeated comparisons. Their validity on all extensions is
independent of the prior. Strict slack allows rational approximation.
Discard outputs with g ≤ th/4, replacing them by the empty output
with gain zero. The discarded gain on each such run was at most
tc/2 by (2), including runs of nonpositive gain. Thus for the new
gain g' we have E g' > t E c/2. The success probability p is positive
and g' ≤ h on success. Repeat independently until success. The
expected total comparison count is E c / p < 2h/t even when success
and cost are dependent. Take δ = t/4. Conversely 3 implies 2 at a
sufficiently low price. An exact solver gives 3 with A empty and δ = 1.

## Why this suffices for arbitrary matroids

Take a test instance M on n labels in the [surplus game](SURPLUS_GAME.md#the-contraction-test)
at b = 36. Use the dual Q with reversed prices. Its promise gives

    r_Q(X) > 2|X|/9   for every nonempty X.

Form the direct sum of **five copies of Q** and truncate its rank
to h = n. Before truncation every subset satisfies the same strict
rank bound by addition (except the empty set). The total rank
exceeds n and truncation leaves every nonspanning rank unchanged.
Hence we have exactly (1). We may even require this particular form
of the test matroid, including the supplied untruncated copies.

Run 3. Give each copy the same reversed order, breaking cross-copy
ties by copy index. Any comparison takes at most one original comparison.
The copies need no independence. Even after deleting A, each truncated
winner wins in its own copy with just its local deletions. Truncation
only stops greedy early, and the untruncated sum acts separately.
Take a copy with largest local gain. Its sets C of deletions and D'
of certified winners have

    |D'| − |C| ≥ δn/5.

By duality D' consists of losers of M/C. Consequently the original
surplus score before comparison costs is at least

    |C| + |D'| − 2r_M(C) ≥ |D'| − |C| ≥ δn/5.

This wins at a constant positive price. The surplus theorem gives 1.
The scan bound (2) was used on the actual test trees **before**
simulating copies, so no lower bound on simulated comparisons is
needed.

## Two consequences for the search

* On the original promised matroid with rank fraction exactly 1/2
  we now have a route to a linear projected margin without any
  discount on contractions. The same route covers the rest of the
  rank window. It asks only about winners after deleting labels in
  the low-rank problem. No original winner identity need be reported.
* If linearity fails, there are instances of the five-copy form and
  priors at prices t tending to zero such that every experiment with
  expected cost at most Lh has E max(g,0) ≤ tLh. Indeed the player
  can replace any negative output by abstention. These sizes must
  diverge since sorting solves bounded sizes. In particular, even a
  fixed positive chance of making a linear margin with a linear
  budget on every order would settle the question positively.

The open step is a strategy for (1). In particular (2) makes a
search that certifies one target and restarts from scratch expensive.
The more expensive endpoints of the comparisons need to serve many
targets at once.

[Lean](../../LinearMatroid/WideCap.lean) verifies truncation and
winner lifting after deletions, counting distinct expensive endpoints,
the scan inequality given the rank room for D, and pruning and retry
arithmetic. Topological extension, matroid partition, minimax, the
copy construction and the appeal to the surplus theorem are written
arguments.
