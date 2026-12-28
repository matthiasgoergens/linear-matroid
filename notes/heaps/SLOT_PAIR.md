# Solve two crossing families by relaxing one at a time

[Restoring one family](SLOT_PIVOT.md) handles any number of mutually
crossing nested chains in linear total time.

On n priced slots assign compulsory unit jobs to distinct slots in their
half-open windows at minimum total price. Fix one strict order throughout,
breaking price ties by slot index. A and B are two nonempty job families.
For every [a,b) in A and [c,d) in B assume

    a < c < b < d.

**Theorem.** Given solvers for A and B, one call to each plus O(n+m)
deterministic total work suffices for their union, including assignment
and infeasibility detection. Here m counts jobs. The solvers return
the greedy occupied sets under the given strict order. They can use
completely different methods.

In particular two nested chains crossing this way take **linear total
time**, even when every one of quadratically many cross pairs intersects
and the strict nesting depth on both sides is linear. This resolves the
slow example at the end of [the peeling algorithm](SLOT_CROSS.md).
For 5k slots use [i,4k−i) and [k+i,5k−i) for 0 ≤ i < k.

## Algorithm

* Keep A unchanged. Give every B job the earliest B release, leaving
  deadlines unchanged. Compute the optimum X.
* Keep B unchanged. Give every A job the latest A deadline, leaving
  releases unchanged. Compute the optimum Y.

If either relaxation is infeasible so is the original. Otherwise **at
least one of X,Y works in the original**, and any one that works is
optimal. We never compare the total costs of two sets.

To compute X, solve A, then add all the enlarged B jobs as one outer
layer. No A job surrounds one of them, and they all start together.
The [outer layer proof](SLOT_LAYERS.md) allows an arbitrary solved
interior. Use prefix counts and a single two-sided chain of quotas
on the unused slots. Reverse time for Y. These two applications of
the linear quota algorithm account for O(n+m) work. For nested chains
the interior itself is one offline heap, opening at the smallest window
and adding slots as the windows grow.

Test a candidate by assigning the earliest available chosen slot to
each job in deadline order. Missing a deadline means failure by the
usual exchange argument. The [bitmap successor structure](SLOT_CROSS.md#recover-the-assignment-in-linear-work-for-arbitrary-windows)
makes the test and recovery linear. On chains one may first check just
the counts in each window, processing each chain from inside out.

## Why two attempts suffice

Consider the common relaxation R enlarging both sides. Its occupied
sets of size m are bases of a transversal matroid. For any nonempty
subfamilies I of A and J of B write U and V for their original unions.
The window union of I together with J is the interval from the first
I release to the last J deadline. It is **unchanged** in all four
instances. Therefore every R basis T satisfies

    |T ∩ U| + |T ∩ V| ≥ |T ∩ (U ∪ V)| ≥ |I| + |J|.

By Hall, within R the X problem imposes exactly the original A tests
|T ∩ U| ≥ |I|. All mixed tests and the enlarged B tests already hold.
Likewise the Y problem imposes exactly the B tests. The original
imposes both sets of tests.

Suppose X fails some B test. The displayed inequality gives **at least
one unit of slack in every A test**. Every single-slot exchange in R
therefore keeps X feasible for its own problem. Unless X is the greedy
optimum of R, some such exchange improves it, a contradiction. Indeed
take the first difference from the greedy basis in price order. This
missing greedy winner has a fundamental circuit with a later member
of X since the earlier members agree.

Thus a failed X is the unique greedy optimum of R. A failed Y would
be that very same set. But Y passes all B tests. This proves the claim.
The same proof applies to two families of lower quotas on any common
matroid whenever each cross pair of counts sums to at least the sum
of the demands on every basis. The common optimum need never be found.

## Implementation and checks

[Python](../../scripts/slot_pair.py) recognises the two-chain case by bucket sorting
on increasing start and decreasing end at ties. The first increase
in deadline starts the second chain. Check the three extreme endpoint
inequalities. The code uses the earlier peeling driver on each relaxed
input. It removes the enlarged family on the first round, leaving
at most one nested chain, so a constant number of passes suffices.

[Exhaustive checks](../../scripts/check_slot_pair.py) compare with enumeration.
Default Python selection backends scan repeatedly for testing. For
the Lean solvers use the following from the repository root after
building LinearMatroid.LinearRun. The bridge uses integer inputs
and subprocesses outside the RAM analysis.

    from slot_pair import schedule
    from slot_cross import lean_tree
    from slot_layers import lean_choose
    k = 40
    jobs = [(i,4*k-i) for i in range(k)] + [(k+i,5*k-i) for i in range(k)]
    print(schedule([(13*i)%37 for i in range(5*k)], jobs,
                   tree=lean_tree, choose=lean_choose))

[Lean](../../LinearMatroid/SlotPair.lean) proves the abstract two-optimiser
lemma from the mixed inequality, unit change bound and improving-step
property. The interval reduction, runtime and orchestration are paper
arguments. Repeated application down a deep decomposition can charge
the same slots many times. Arbitrary windows remain open here.
