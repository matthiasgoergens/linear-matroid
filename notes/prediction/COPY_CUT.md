# Copy membership along hidden comparison edges

Start from a basis B and mark every improving exchange bx, b in B,
x outside B and x cheaper than b. Suppose most vertices have many
marked neighbours, but only O(n) marked edges have one endpoint
in the optimum and the other outside it. Can we discover the answer
without learning the dense graph?

**Yes, at a degree threshold slightly above log n.** This works
on arbitrary matroids. A marked edge is evidence that the endpoints
should get the **same membership bit**. Copying bits risks spreading
a single wrong guess to many vertices. We correct a bit before
letting anyone use it as a source. Neither the corrections nor the
initial bits have to be found individually.

## Statement

Write G for the minimum basis in a strict order on n ≥ 1 labels.
Set H = 1+log* n, L = ⌈H log₂(2H)⌉, P = L(1+log₂ L),
s = ⌈√(P log₂(2n))⌉ and D = s². Round P up if desired.

Suppose all but O(n/D) **nonisolated** vertices in the improving
graph have degree at least D. Suppose at most O(n) improving
edges cross the cut (G,E−G). Then exact optimisation takes expected
O(n) comparisons on this order. No conditions on minors or other
orders are needed. The algorithm works on every order, with the
[general bound](../general/FUTURE_TREES.md) available by interleaving.

Isolates cost nothing after one [batched extrema](../../THEORY.md#verification-and-sampling)
test. An isolated row is cheapest in its fundamental cocircuit,
an isolated outsider dearest in its fundamental circuit. Hence both
keep their reference status.

Here is a more general interface. Each vertex has a public list of
potential neighbours. An arc is active if a specified comparison of
its two endpoint weights holds, in either prescribed direction.
The desired relation on bits is public per arc, equality or inequality.
Use any target basis, including the greedy answer in a relaxation.
One may set aside labels of known status. For each remaining vertex v
let d_v count distinct active neighbours, b_v those giving a wrong
relation. Put

    q_v = (1−1/D)^d_v,     a_v = 1 + q_v + … + q_v^(s−1).

The sufficient conditions are

    Σ a_v = O(n),      Σ a_v b_v = O(n),      Σ q_v^s = O(n/D).

For the stated degree condition treat the O(n/D) exceptional vertices
as automatic errors and omit them from the **second** sum. Their
scan costs are at most s each, and for other vertices q_v ≤ exp(−1).
More generally one may ignore any O(n/D) vertices in the second sum
without telling the algorithm. Use the first and last sums as given.

## Build a menu, without knowing any bits

Run s rounds. Independently in each round sample every label with
probability 1/D as a source, even labels that already found a
neighbour. For each still waiting vertex find any active neighbour
in this sample. On success record it as parent and stop looking
for that vertex. Two extrema batches suffice per round, separating
the two possible comparison directions. For w waiting labels and
u sampled sources the expected cost is O(w+u). The expected waiting
time truncated at s is a_v, and all source batches together have
expected size n/s. Thus the expected cost is linear.

A link is bad if copying the true parent bit with its prescribed
relation gives a wrong bit. In a round while waiting, the chance
of sampling any bad neighbour is at most b_v/D. Summing over rounds
gives expected O(n/D) bad links, even if the extrema rule favours
the bad neighbours. The expected number still waiting at the end
is O(n/D). Give these arbitrary predictions.

A **source** below means a label that was sampled at least once.
Describe the true bits of all sources in order of first sampling.

1. If a source has known status, use it. If it had no parent
   strictly before its first sample, send its bit explicitly.
   The expected number of explicit bits is at most Σ a_v/D.
   Indeed sampling v in a round is independent of whether it was
   still waiting at the start.
2. Otherwise copy the bit from its recorded parent with the public
   relation. That parent was sampled strictly earlier. Flip the
   result exactly for bad links. This reconstructs every source
   correctly by induction. The expected number of flips is
   O(n/(Ds)). A bad link recorded in round j can require a flip
   only if its child is sampled in a **later** round. Conditional
   on all choices through j this has probability at most s/D = 1/s.

Partition the n labels in public order into blocks of D. Send
one bit per block saying whether it contains flips. In a nonempty
block list the local indices of flips, with a last-entry bit on
each. Each index including that bit costs at most 2s bits since
s² ≤ 2^(2s−1). This is decodable with no side information about
the number of flips. Expected total description length is
O(1+n/D). In particular a rare flip does not cost log n bits.

Now predict each linked vertex directly from its parent's decoded
bit. Only the bad links and vertices still waiting can be wrong.
The code and prediction are existential. The transcript determines
the waiting times, roots, parent links and decoder. Enumerate
**all** strings up to a chosen budget and discard malformed ones.
The algorithm receives no bit of advice.

## From a short description to the exact answer

For clarity assume D ≤ n, sorting the bounded smaller cases.
With constant probability the true description has length at most
C n/D and the corresponding mask has at most C n/D errors, for
a sufficiently large constant C by Markov and a union bound.
For each decoded mask choose a nearest basis by structural search.
The good basis is within 2C n/D bits by the triangle inequality.

Apply the [approximate menu theorem](FRACTIONAL_PROBES.md) with
radius ⌈C n/D⌉ in exchanges and sorted sample size
⌈n/log₂(2n)⌉. There are at most 2^(1+C n/D) candidates. The cost
is O(n) comparisons and every survivor on the good event is
within O(C n log₂(2n)/D) = O(C n/P) bits of G. Run
[single prediction repair](../repair/SAMPLE_POTENTIAL.md) on
any survivor. Conditional on a good transcript the expected cost
is O((1+C)n). An empty menu or no survivors means a failed trial.

For an advice-free implementation try C = 1,2,4,… with fresh
rounds, limiting each trial to a sufficiently large absolute
constant times (1+C)n comparisons. For all large enough C the
failure probability is at most 1/4, by Markov for the description,
errors and scans, then Markov for fresh repair coins given a good
prediction. The hidden constants in the hypotheses determine the
first such C. Doubling the budgets gives linear expected cost.
Every completed repair is exact. With a relaxation as target, run
the menu theorem on that relaxation and repair in M if the target
is within O(n/P) bits of G. Alternatively solve the relaxation
itself exactly first, then repair.

## Why this helps with assignments

In the [private fallback model](../certificates/SWITCH_LISTS.md)
a job vertex represents its fallback. On an active edge the real
item is cheaper. It is impossible for the job to keep its fallback
and the item to be unused, since that gives an immediate improvement.
Thus a crossing edge must join a displaced job to a selected item,
and every active edge of that kind crosses. Its two endpoint bits
are 0 and 1. On the dense wings, where just one endpoint switched,
the bits agree. Only **active** edges of the changed submatrix
count. The [slot loss](../certificates/SLOT_LISTS.md) transfers
the result to a fundamental relaxation with Δ = O(n/P).

For example, take k² ordinary jobs and k² ordinary real items.
On k of each put a complete rectangle, on the rest a perfect
matching. Add k² extra jobs and k² extra items, joining each extra
vertex to every ordinary vertex on the opposite side. Use four
successive price bands, cheapest first,

    ordinary reals, extra fallbacks, extra reals, ordinary fallbacks.

The cheapest half is feasible. All vertices have active degree
at least k² and only O(k²) active edges cross. To see a limitation
of uniform lists, replace the single rectangle by disjoint squares
of widths 2^j with multiplicities ⌊k²/8^j⌋ for j ≥ 1, using a
matching for all leftover ordinary vertices. Total square area is
still O(k²). For any fixed t, choose a fixed width above 4t.
Each square of this width has only t job hubs and t item hubs in
the two lists, so a trimmed matching covers at most 2t of its
ordinary pairs. There are Θ_t(k²) missing ordinary pairs. The
new test succeeds even here. This separates the guarantees of the two
methods. Other methods can easily solve this particular example.

## Scope

[Lean](../../LinearMatroid/CopyCut.lean) checks the equality decoder
with earlier sources, nonpropagation of errors, the sum of the
first-hit bounds and the block cost inequality. The sampling,
menu theorem application and comparison bound are written arguments.

The general problem remains open. In particular, a sparse crossing
cut can have many vertices of intermediate degree. Treating them
all as rare exceptions would invalidate the scan or description
bounds. A useful next target is to combine different degree scales
without having to describe each low-degree membership separately.

[Screening small cuts](CUT_ATOMS.md) reduces the threshold from
P log n to P with a degree bound and small-set expansion.
