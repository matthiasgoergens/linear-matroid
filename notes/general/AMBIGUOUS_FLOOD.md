# Ask for advice only when a block test is ambiguous

[Counting unseen winners](UNSEEN_FLOOD.md) gives a second counter
with linear total value, allowing label-dependent probe budgets.

The [flood algorithm](FLOOD.md) sends a sparse mask of outsiders
after every pass. We can dispense with that mask by probing one
extra threshold. The new cost depends on **how many different
blocks encounter the same outsider**.

Write H = 1 + log* n, c = ⌈log₂(16H)⌉ and q = ⌊√c⌋. Keep these
parameters fixed for the whole solve, including exact repair calls.
Here is one sufficient condition for an expected comparison bound of

    O(n H c² / log₂ c).

In every prediction node, for every closed nontrigger outsider y,
count the earlier closed blocks containing a winner adjacent to y
in the true local exchange graph. Suppose that count is less than
2^q. There is no bound on degrees inside those blocks, on terminal
outsiders or on the number of later blocks adjacent to a winner.
One can take the condition over all minors and their duals,
reversing the inherited order on dualisation. It suffices on the calls actually reached, almost surely.
An aggregate relaxation is given below. The improvement over the
general bound is conditional.

## The interval decoder

Use the plan, anchor sample, header and traversal of FLOOD §§1–3.
For each outsider y maintain a public interval [lo,hi] containing
its slot, the number of anchors strictly before it. Anchor labels
have singleton intervals. In pass zero take the full interval
for nonanchors. A test at t is ambiguous if lo < t ≤ hi.

Keep the existing forecasts. For outsiders these test the largest
trigger position among earlier adjacent blocks, or zero if none.
Also forecast the position of the outsider's **own** trigger for
closed outsiders. Use a blank for terminals. Positions count anchors
at or before the trigger. Record interval bounds implied by all probe
answers, including those settled via the sorted chain.

Send separately the identities and block numbers of geometric
exceptional outsiders, those in closed blocks whose slot is at
least the position of their own trigger. Use the header to handle
triggers directly. At block i, on reaching an edge from a visited
winner to an active outsider, decide whether to enter that outsider.
For an ordinary nonexceptional outsider membership is equivalent
to slot < tᵢ. Indeed a crossing outsider is strictly after the
trigger, and an internal one satisfies the inequality by definition.
The decoder therefore acts as follows.

* If hi < tᵢ enter. If lo ≥ tᵢ stay out.
* Otherwise ask one yes/no question, cached for the pair (i,y).

For each y, on its **first** ambiguous question, read a single
integer. Zero means all answers are no. A positive j means enter
on the j-th ambiguous question. There is at most one yes because
the decoder removes the block before starting the next. The encoder
can simulate the same deterministic walk with the true answers.
Induction on the walk gives identical questions, and connectivity
and the forward edge property give precisely the true blocks.
The decoder knows when to read an integer without a mask.

Each y needing an integer had an unresolved forecast in the
preceding pass. For an internal ambiguity this is the own trigger.
For a crossing ambiguity, the last crossing position t satisfies

    lo < tᵢ ≤ t ≤ slot ≤ hi.

Thus its test also straddles the interval. In pass zero count all
labels as unresolved. Count a label once even if both tests fail.

## Quantitative bound

Code j by the binary gamma code for j+1, of length
ℓ(j) = 1 + 2⌊log₂(j+1)⌋. Under the stated condition a positive
j is at most 2^q. Thus each integer costs at most 3q bits, including
the case of a terminal outsider with arbitrarily many no answers.
More generally let Xᵢ be the sum of (ℓ(j)−3q)₊ in the messages
for pass i across one prediction traversal, and X = maxᵢ Xᵢ.
It suffices that **E X ≤ cn** per prediction of size n (replace
n by the size of that prediction in repair calls), conditional on
entry and the fixed input. This permits long runs on a sparse set.

Use independent record populations as in FLOOD §4 for

    K = ⌈log_q(4096H)⌉,    b = 65536c,    p = 2^(−c).

Each pass uses b+c weighted comparisons per forecast, at most two
forecasts per label. The prefix codes can be decoded as branches
of the population, filling unused probability with blank records.
Truncate malformed walks at the finite maximum number of tests.
The candidate search, trigger skips, projection and bit patches
are unchanged. Only the last-crossing and winner forecasts are
needed for the final cover.

Here are details of the bill for one prediction of size n. Let V
be total nonleaf volume, Rᵢ the number of unresolved labels over
that traversal in pass i, R₀ = V, J the number of bit patches,
and T the geometric exceptions plus skipped triggers. T includes
winner exceptions for the final cover even though the decoder
only receives the outsider exception list. As in FLOOD,

    V ≤ 4Hn,    pV ≤ n/4,    E T ≤ n/1024,    J ≤ 2(R_K+T).

Let Z be the combined header and geometric message length for a
single pass. In an m-label node with L = ⌈log₂ m⌉, send a count
and pairs of indices in L+1 bits per field. The expected geometric
count is at most m/L². Including the ordinary header the expected
cost is O(m/L) conditional on entry before sampling. Since L at
least halves at successive nonleaves, increase the absolute cutoff
so E Z ≤ n. The same messages serve every pass.

Track the true record in population i over the whole traversal.
Its initial mask costs n bits, patches cost at most cJ+2pV bits,
and mass growth at most 4pV bits for the two probes. The true
record gains at least b bits per unresolved label. Therefore

    65536c Rᵢ ≤ 3n + Z + cJ + X + 3q Rᵢ₋₁.

Put A = (3n + Z + cJ + X)/(32768c). Since q² ≤ c,

    2q Rᵢ ≤ q A + Rᵢ₋₁,      R_K ≤ A + V/q^K.

This is a pathwise argument. With E X ≤ cn we obtain

    E R_K ≤ (2n + 2 E R_K + 2 E T)/32768 + n/1024.

The expected misses are at most E(R_K + T) < n/96. The geometric
repair argument of [PREDICT](../repair/PREDICT.md) now gives the stated
comparison bound since K = O(c/log c). To dispense with any
promise, truncate the attempt after n H c² comparisons or n H c²
cumulative exact-call volume, whichever comes first. On truncation
run ordinary FLOOD with independent coins. On qualifying inputs
the expected untruncated volume is O(n), so Markov bounds the
fallback probability by O(1/log c) including both cutoffs.
On other inputs the overall bound remains O(n H c²).

## Why a single token can be long

Take h ≥ 2, cap a ≥ h+1, h winners xᵢ and h groups of a private
winners each. Outsider tᵢ is adjacent to its private group and xᵢ.
One extra outsider y is adjacent to all xᵢ. Realise this as a
binary matroid by taking identity columns for winners and neighbour
indicators for outsiders.

Put winners first and use t₁,…,tₕ as the sorted anchors. Insert y
immediately before tⱼ. At insertion it joins h−j+1 remaining x's,
so its component has size at most h+1. Each tᵢ closes a block even
without its xᵢ. The j-th block takes y and all remaining x's.
For all j the basis, trigger identities, trigger positions and
every slot except y's are identical. Leave y's interval at [0,h].
It is encountered at each of the first j triggers and admitted
at j. There are no geometric exceptions.

Thus even one ambiguous outsider can require log₂ h bits in the
worst case for exact reconstruction from these data. This example
uses a prescribed cap and anchor sample. It is a lower bound on
the message, not on optimisation or on the probability of such
a transcript in the algorithm.

[Lean](../../LinearMatroid/AmbiguousFlood.lean) verifies the interval
decision, unresolved-test charge, token transition and recurrence
(with integer scaling). The algorithm composition, probability
and code bounds are written arguments. The [decoder test](../../scripts/check_ambiguous_flood.py)
checks 10,000 generated graphs and all insertion positions for
2 ≤ h ≤ 16.
