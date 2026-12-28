# Restore just one family of windows

There are n numbered slots with arbitrary prices. Each of m compulsory
jobs needs one distinct slot in its half-open integer window [a,b).
Minimise the price of the occupied set, with ties broken by slot ID.

**Theorem.** Suppose there is a common cut c with a ≤ c ≤ b for every
job. Slots below c are on the left. Partition the jobs into ordered
families such that across families both endpoints are nondecreasing.
Within a family the windows may be arbitrary. One linear scan after
one chain-of-quotas solve identifies at most **one** family to solve
in its original form. Given its optimum, another chain solve suffices.
All overhead including assignment and infeasibility detection is
deterministic O(n+m) total work on the word RAM.

In particular this gives linear total time for **any number of nested
chains with every pair from different chains crossing in family order**.
It extends the [two-family result](SLOT_PAIR.md) and permits arbitrary
strict depth and quadratically many crossings. For example, take k
families of h jobs with windows

    [ih+j, kh+(i+1)h−j)    for 0 ≤ i < k, 0 ≤ j < h.

Here c = kh. Each family is nested. Across families both endpoints
increase strictly. No condition on price order is needed.

## Forget which release went with which deadline

Reject m > n. For the remaining jobs sort releases and deadlines
**independently** and pair them by position. Call this instance R.
Its feasible occupied sets are the m-sets whose sorted slots fit the
paired windows in order. Indeed any inverted assignment can be swapped
into order. Equivalently every prefix contains at least as many occupied
slots as deadlines reached and at most as many as jobs released. These
are exactly the [two-sided chain quotas](SLOT_LAYERS.md). Every original
assignment satisfies them. The paired windows are nonempty since the
original releases and deadlines admitted a pairing with a < b.

Solve R. If infeasible, stop. Count q, the number of chosen slots below
c. Put boundaries at the cumulative family sizes, including 0 and m.

* If q is a boundary, use the occupied set just found.
* Otherwise let L < q < U be the consecutive boundaries around q.
  Restore the original windows of **only** that family, leaving the
  other families paired as in R. Solve this intermediate instance D.
  If infeasible, the original is infeasible. Otherwise use its occupied set.

Finally recover an original assignment by deadline order with the
[linear successor algorithm](SLOT_CROSS.md#recover-the-assignment-in-linear-work-for-arbitrary-windows).

## Why the second solve cannot escape

Write F for the original problem. As families are ordered by both
endpoints, in any of the three problems we can sort the assigned slots
by family, swapping inversions between distinct families. Within one
family, replacing the windows by the independent pairing only relaxes
the problem. Thus F ⊆ D ⊆ R as sets of occupied sets.

A family assigned entirely left needs only its releases, since all
deadlines are at least c. A family entirely right needs only deadlines.
So at **every boundary count**, R implies F. For a count strictly
between L and U, D implies F since it keeps the sole potentially mixed
family intact.

Could the optimum of D move strictly beyond a boundary? Follow an
improving path in R from that optimum to the optimum of R, using the
lexicographic order of occupied sets with cheaper slots preferred.
Such a path exists since the occupied sets are bases of a transversal
matroid. At the first difference insert the missing greedy winner and
remove a later member of its fundamental circuit. An earlier-only
support would contradict greedy acceptance. This improves the set and
each exchange changes the left count by at most one.

The path must therefore visit a boundary after at least one improvement.
There the solution is feasible even in F, contradicting optimality in D.
This proves the algorithm. The path is never computed.

## Work and implementation

Use counting sorts on endpoints. For automatic grouping, order by
increasing (release, deadline) and cut wherever the maximum deadline
so far is at most the minimum remaining deadline. This finds the finest
boundaries in that ordering. In the strictly crossing chain example
all inter-family boundaries are found and extra cuts preserve nesting.

In D the independently paired exterior jobs are mutually agreeable
(both endpoints nondecreasing) and none strictly surrounds a restored
job. Hence solve the restored family alone and add all exterior jobs
as [one outer layer](SLOT_LAYERS.md#the-step-that-removes-the-interval-tests).
For nested families the interior is one offline heap. In particular
there is no loop over families running a fresh solver on all n slots.

[Python](../../scripts/slot_pivot.py) uses the existing peeling driver. On the chain
class its first pass removes all exterior jobs and the remaining nested
jobs need at most one more pass. For arbitrary interiors the driver
may spend superlinear time there. The default scan backends are for
[small exhaustive checks](../../scripts/check_slot_pivot.py). For the linear solver
backends, with subprocess and serialisation costs outside the RAM bound,
use e.g.

    from slot_pivot import schedule
    from slot_cross import lean_tree
    from slot_layers import lean_choose
    jobs = [(0,5),(1,4),(1,6),(2,5),(2,7),(3,6)]
    print(schedule([4,6,1,5,0,2,3], jobs, tree=lean_tree, choose=lean_choose))

[Lean](../../LinearMatroid/SlotPivot.lean) checks the abstract boundary
argument from the improving-step and feasibility properties. The
scheduling reduction and work analysis are written proofs. With just
one arbitrary family this reduction can return the entire input.
Linear total work for unrestricted windows remains open here.
