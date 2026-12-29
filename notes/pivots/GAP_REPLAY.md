# Pay for exit times instead of all separation times

[First spanning times](SPAN_GRID.md) remove the additive bucket count in the hole code and skip the addresses of slice loops.

[Direct gap search](DIRECT_GAPS.md) avoids exit dates altogether for a fixed grid.

We can repeat [posterior cleanup](../prediction/CLEAN_POSTERIOR.md)
at every level of a pivot search **with the same constants**. The
accounting uses the original record once for the entire run.

There is also an elementary proof of [pivot escape](PIVOT_ESCAPE.md)
which bypasses the Gaussian channel. Its main step is a deterministic
comparison bound for arbitrary inputs. Only labels that leave the
search need to pay for a depth. Previously the [one-forest code](../general/SPLIT_CODE.md)
paid for the separation depth of every forest edge.

## 1. Fill holes in a known ordered partition

There are k numbered buckets in order, possibly empty. We know the
bucket of every label except a known set F of f holes. In each
bucket contract earlier buckets and restrict to this one. Suppose
every component of every resulting slice has more than b labels,
b ≥ 1. Then the unknown assignments have a prefix code of length

    O(f + k + (f/b) ceil(log₂ k)).                            (1)

The matroid and known assignments are public. We receive no basis.
In particular if f < b one can drop the last term, however large k is.

First choose a basis minimising total bucket index. Send just its
intersection with F as f bits. Among bases with this intersection
the decoder minimises total index on the known labels. The unknown
contribution is fixed, so the result is also optimal. Thus in the
fundamental graph every exchange points weakly forward, from a
basis label to an outsider. The induced graph inside each bucket
has precisely the components of the slice, as in [component closing](../general/SEAL.md).

Identify all known vertices of each bucket to one vertex called
its anchor. Keep the holes separate. The decoder can do this before
knowing their assignments. Retain arc directions and discard loops.
Choose an undirected spanning tree per component of the internal
arcs after identification. There are at most f tree edges altogether,
since any component with an anchor contains just one anchor.
Send the in- and out-degrees of these trees in unary, including
both counts at each anchor. This costs O(f+k) bits.

Use any acyclic realisation in the collapsed graph. The sum of
target minus source bucket indices is determined by the two degree
lists and is zero, so all chosen arcs are internal. Acyclicity
and edge count now force exactly the original components. Read
the bucket directly in components with an anchor. Each remaining
component consists entirely of holes and has more than b vertices.
Send its index in fixed width in public component order. This proves
(1). One aggregate vertex per known bucket suffices even if different
components inside that bucket touch different known labels.

## 2. Read a sequence of refinements backwards

Fix a balanced binary search among public ordered pivots. We can
use one bucket per gap and one singleton per pivot. Pad to 2^D
buckets, with 2^D = O(n). At each level ask for the next address
bit of every active label. Decisions of equality use identity.
Some labels leave after these requests. Optionally remove labels
at level zero. Their stopped addresses consist of the bits learned
so far. The following counting statement allows very general exits.

* At the end of each level, the matroid on survivors is obtained
  from the input by the recorded deletions and contractions. Use
  a single global minor, even when its ordered slices are known.
* At this point every component of every current bucket slice has
  size greater than b. Empty buckets cause no problem.

Write q for the total number removed, and L for the length of any
prefix code for the vector of exit levels, with a separate symbol
for survivors. The entire vector of stopped addresses has a code
of length

    L + O(n + nD/b).                                          (2)

Send the exit information and one deletion/contraction bit per
exit. This gives all intermediate global matroids. Apply (1) at
the final level with every survivor a hole. Going back from level
j to j−1, we know the level j−1 buckets of labels surviving level
j by truncation. The holes at level j−1 are precisely the labels
removed at j. Apply (1) to the matroid just after level j−1.
Send one last bit per such hole, the bit requested at j. Exits
at zero have empty addresses. Each label pays as a hole just once,
and the bucket counts sum to less than 2^(D+1). This proves (2).
In particular L ≤ n + q ceil(log₂(D+1)) by a mask and dates.
It is permissible to pay the conditional entropy of the dates in
an expected bound, using the public information before the search.

### A deterministic application

After every level remove all components of size at most b in the
current slices. Solve them exactly, contract their winners and delete
their losers in the global matroid. Greedy factors through the slices,
so the decisions remain correct. Moreover removing whole components
this way preserves the others. In each bucket the contracted basis
of a removed component spans that component over the earlier buckets.
Inducting along buckets, the span of all earlier buckets together
with the contracted basis labels of their removed components is
unchanged. Later contracted basis labels are independent over the
whole prefix, so they do not affect it.

With b = max(1,D) the search and exact decisions cost

    O(n + q log₂(2+D))

deterministic comparisons on each order, excluding pivot preparation.
One can defer all local solves. Use the same fixed basis per removed
component on every order, known from the revealed slices. The same
span argument preserves the other slices and hence the active
answers. Store the removed minors for later solving in O(q log₂(2+D))
comparisons by sorting. The client now requests only address bits,
so use [discounted path search](../general/SPLIT_CODE.md#discount-a-completed-path-once)
with initial weights from (2). Assign each feasible transcript
the mass of a shortest description. The discount argument costs
O(n + log₂(1/mass)) on the actual transcript. This is a partial
solver. It leaves all final large components unsolved.

## 3. A single budget for arbitrarily many cleanups

Now take the [local record](../prediction/LOCAL_RECORD.md) of
reciprocal price R. At every level, including zero, run the first
cleanup of [Clean posterior](../prediction/CLEAN_POSTERIOR.md),
with **no omissions**. Optimise over comparisons and global batch
fixings, without persisting a split into separate minors. A pending
slice may be solved as an experiment and its decisions reported.
A small component of size m ≤ b cannot survive if the general exact
rate through b is below R/12. Indeed reporting it correctly saves m
decisions and cannot increase expected residual variance. Therefore
(2) applies to this client even though its fixings can be wrong.

Here is the accounting for any finite sequence of such calls.
Between calls permit arbitrary further comparisons, including
adaptively prepared experiments. A simulator may retain extra
private answers provided the client conditions only on information
it actually receives. Include all coin choices available to the
client in its history. Let P be the expected number of comparisons
outside calls, including simulator overhead. Let c,q,e denote
expected comparison, fixing and local error totals inside calls.
Pay each comparison explicitly requested inside a call once, even
if cached. Let J sum the expected drops in residual variance in
the calls. Their objectives were nonnegative, so

    12 c/R + 48 e ≤ q + J/1000.

Outside calls the residual mask is unchanged and its conditional
variance can only decrease in expectation. Thus J is at most the
total expected drop. As before, the final lifted answer differs
from the original in at most twice the cumulative local errors.
Use the record for the whole simulation, including its private
comparisons. The client sees a coarsening, so its movement bound
still holds. We get

    0.1735 q ≤ (P+c)/R + 4.002 e,
    J ≤ 1000 (P+c)/R + 2e,
    q + c/R + e ≤ 32 P/R.                                     (3)

This argument charges all calls together. In particular a caller
spending O(n) comparisons outside the cleanups can restore the same
conditional guarantee after every single comparison at total
expected cost O(n). The bounds are expectations on the record.
There is no uniform worst-input cleanup cost here.

## 4. The only remaining address cost is timing

Prepare the pivot search at expected cost P₀. Use the
[stopped path simulator](../channels/STOPPED_PATHS.md) on the
client of §3. It performs the ordinary cleanup queries at unit
cost. The proof there charges the *additional* path comparisons
to O(n + H(T)), where T is the stopped address vector conditional
on preparation. The client can define its policies from its own
prior and answers, independent of private lookahead. By (2) and (3),

    R q + c ≤ O(P₀ + n + nD/b + H(exit vector | preparation)).  (4)

For D ≤ b and P₀ = O(n), if the entropy on the right is O(n),
the full search costs O(n) expected comparisons and leaves only
O(n/R) expected omissions. Its surviving posterior still has the
local guarantee, conditional on the **client** history.

With no assumptions on timing, that entropy is at most
n + q ceil(log₂(D+1)). If log₂(2+D) ≤ c₀ R for a sufficiently
small absolute c₀, absorb the q term in (4). We may use b = max(1,D)
since even sorting then costs less than R/12 per label for large R.
This recovers the doubly exponential pivot range without a spectral
or Gaussian estimate. To bound original threshold intervals hit,
use the two [optimistic tests](PIVOT_ESCAPE.md#recover-the-interval-bound-without-locating-the-omissions)
on the known addresses with **all** exits as omissions.

Conversely for D ≤ b and linear preparation, if q ≫ n/R the
conditional exit vector must carry Ω(Rq) bits. This remains true
given the identities and final fixing polarities of all exits,
which cost only O(n) bits. It isolates a specific obstruction:
a large mass of removals must have unpredictable dates even when
their identities and guesses are supplied. The [known reporting
obstruction](../lower-bounds/CUT_BARRIER.md) has a public optimum,
so our client could finish on it at level zero. We have not ruled
out expensive timing on the record itself.

## 5. How far apart can two possible prefixes be?

Take any two reached post-cleanup histories, even at different levels.
First suppose they have identical deletion and contraction masks, hence
the same global residual matroid M. Let A and B be known prefixes of
their respective residual orders. These can come from different
pivots. Put X = A − B and choose **any** set C with

    A ∩ B ⊆ C ⊆ B.

Consider the single matroid N = (M/C)|X. If s₁ and s₂ are its exact
solution costs in expectation under the two respective conditional
laws, then

    R |X| ≤ 12 (s₁ + s₂).                                     (5)

Indeed in the A history every winner of N wins globally. All
predecessors of a member of X belong to X or C. In the B history
every loser of N loses globally, since all of C precedes X. These
two reports have sizes rank(N) and |X| − rank(N), regardless of
their different input laws. Apply the conditional cleanup guarantee
to each and add. The solvers may use different strategies. Thus
every nonempty directed difference must itself support an expensive
minor for every intermediate contraction. In particular no such
difference of size m with general rate R(m) < R/24 is possible.
This also applies to two prefixes at one history.

### If the removal masks disagree

Give each label its status live, deleted or contracted. Let Y be
the labels with different statuses. Perform just the common deletions
and contractions to get M₀. On the common live labels take prefixes
A,B of their induced orders and define C,X as before. Use

    N₁ = (M₀/(C ∪ Y))|X,           N₂ = (M₀/C)|X.

The winner test in history one still works because every extra
contraction and every possible extra predecessor belongs to Y.
The loser test in history two still works because every member of
C is live and precedes X. Both tests compare rank gains in M₀.
The rank gap rank(N₂) − rank(N₁) is at most |Y| by diminishing
returns and unit rank increments. Therefore for costs s₁ on N₁
and s₂ on N₂ under their respective histories,

    R (|X| − |Y|) ≤ 12 (s₁ + s₂).

For example, at scales with R(|X|) ≤ R/48 this forces |X| ≤ 2|Y|.
A change in just one fixing cannot explain a large rearrangement
on these scales. Large differences remain possible.

[Lean](../../LinearMatroid/GapReplay.lean) checks the repeated-call
budget, absorption, completion of a partially specified basis cost,
the collapsed endpoint test, address budget and the two rank tests in (5). The forest and
policy constructions, coding and probabilistic composition are
written proofs.
