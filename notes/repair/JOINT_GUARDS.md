# Sharing the rank cost of missing comparisons

[Exchange pairings](../rivals/CHAIN_RIVALS.md) give another joint bound when the predictions form a basis. A chain chosen after testing pays for missing comparisons.

A comparison that we failed to learn may be useful in isolation
and redundant after other tests. We give a bound that charges its
rank **when first needed** and refunds the part still unused at
the end. It works with unrelated, overlapping predecessor sets.
The algorithm only sees the weaker comparisons. The stronger
ones can even be counterfactual.

## A comparison bound

Use the [window notation](GUARD_WINDOWS.md), with L the common
solver rate and P = L⌈1+log₂ L⌉. Minimise with ties broken. Suppose
we prepare any true comparisons, paying for the preparation. In one
orientation choose targets T predicted to lose. Let A(x) be all
known cheaper labels for x, including transitive consequences.
In the reversed dual do the same to predict winners. Leave U
undecided. The three sets partition the ground set.

For either orientation, a run for A scans distinct targets. Just
before scanning x insert all of A(x) not yet present. Require x
to raise rank, then insert it too. Write b(A) for the longest run.
Every sequence of actual winning targets in cheap-first order is
a run, since the test only removes earlier labels. This is the
[joint price](../certificates/JOINT_PRICE.md) test.

For analysis give each target an arbitrary stronger requirement
R(x) ⊇ A(x). For each A-run keep two sets S and F, initially empty.
At x pay

    c = r(F ∪ R(x)) − r(F ∪ A(x)).

Update S by adding A(x) and x, and F by adding R(x) and x.
Let k be the maximum over A-runs, including the empty one, of

    Σ c − (r(F) − r(S)).

Then **b(A) ≤ b(R) + k**. Denote the two orientations by + and −.
After preparation the expected comparison cost for exact optimisation is

    O(n + min [ L |U| + P Σ_{±} (b(R) + k) ]).

Indeed search over target partitions using the observable b(A)
in each orientation. Freeze the predictions, solve the minor on U
and use [mask repair](SAMPLE_POTENTIAL.md). Each incorrect freeze
adds at most two mistakes including the frozen label, by the
[window argument](GUARD_WINDOWS.md). The algorithm never searches
for R. Taking R = A gives equality in the run bound, so the point
of R is to analyse a preparation using simpler, stronger tests.

## Why the refund works

Replay an A-run in F. Count a hit if x raises rank after inserting
R(x). Those hits alone form an R-run by diminishing returns.
Let g = r(F) − r(S). Adding A(x) on both sides cannot increase g.
Adding the extra requirements on the F side increases g by c.
Inserting x then decreases g by one for a miss and leaves it
unchanged for a hit. Thus

    misses + final g ≤ Σ c.

There is also a local proof using any increasing potential f that
gains at least one on each eligible R-step. At every prefix,

    length + g ≤ f(F) + Σ c.

The [Lean proof](../../LinearMatroid/JointGuards.lean) checks this
invariant, the transfer to longest runs using the existing potential
duality, and the shared rank bound below. The algorithm and
applications are written arguments.

## How to bound the bill without enumerating runs

* If all extras lie in H, the gross bill is at most r(H).
  Track r(F ∪ H) − r(F). It never increases, and drops by c
  when the extra requirements enter. This recovers the source
  version of the [exceptional endpoint bound](../interleavings/TREE_PEEL.md).
* More locally suppose each extra request is a union of packets
  Bᵢ. Whenever x requests packet i, A(x) includes Cᵢ. Pay at most
  r(Cᵢ ∪ Bᵢ) − r(Cᵢ) **once per packet**, even if many targets use
  it. Insert packets one at a time. The first insertion has the
  claimed bound and later ones are free. The two rules can be
  mixed by assigning some packets to a shared H and tracking its
  residual rank through the other insertions.
* If H consists of fresh coloops outside all targets and observed
  sets, the refund cancels the full cost of any requests using
  only those extras. No restriction on the number of requests
  is needed. More generally, any final rank gap gives a refund.

For a concrete preparation use the [dyadic row queries](GUARD_WINDOWS.md)
with arbitrary public caps tᵢ and Q = Σ tᵢ. This costs expected
O(n log₂(2+Q/n)) comparisons. In hindsight use **any number**
of cuts per row through the cap. Each cut gives its prefix as
extra predecessors to any targets later in that row. For two
consecutive reported lengths a,b (include zero), take C to be
the first a labels and B the strip from a+1 through b. Only
targets inside the strip can lack any of the comparisons for
an intermediate cut. For the packet bound one may give all
such targets the whole strip as extra requirements, including
themselves. This only decreases b(R), and the packet costs at
most the rank increment across the strip. Alternatively abstain
on those targets at cost L per distinct label, or keep just the
requested extras and use the run bound. A target may use many
rows. No assignment to a single witnessing row is needed.

## A gap even for parallel pairs

Take m disjoint rank-one pairs (sᵢ,tᵢ). Predict that all tᵢ lose.
Know sᵢ precedes tⱼ for every i ≠ j, with no diagonal information.
This pattern is feasible, for instance with all sources first.
It can be tested as one group of possible violations by
[cell spanning](../batches/CELL_SPAN.md), retaining the group
assertion on success. Any individual target can still win.

Request the missing diagonal at every target. Now b(R) = 0.
Every vertex cover of the missing comparisons has rank m. Even
the sum of the individual conditional rank increments is m.
But **the first request pays one and all subsequent requests
are free**, since F already contains all sources. Hence b(A) ≤ 1,
and equality holds. The reversed dual gives the same bound for
wrongly predicted sources. This separates the accounting methods.
A direct algorithm can simply compare each pair.

The open issue is to construct inexpensive comparisons whose
missing requirements have small net cost on arbitrary matroids.
A useful test case would be a preparation where many distinct
packets have large individual cost but earlier packets necessarily
span most of each later one on every long run.
