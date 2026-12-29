# Linear comparisons for fractional covers by local exchange graphs

[Public gap blocks](GAP_LOCALIZATION.md) replace the fixed matching
by a cover of all remaining crossings and reduce the dependence on
induced matching size to an iterated logarithm times its logarithm.

[Hidden rectangles](HIDDEN_SCOPES.md) let each rival select only the
rows and columns needed for a fraction of its disagreements.

**Theorem (written proof).** The [scope theorem](SCOPE_PRICES.md)
holds in expected **O(n)** weight comparisons without its trace
condition. For repeated keys the bound below is smaller still.

Recall the assumptions. Give public weighted subsets of the labels,
called scopes. Each label occurs with total weight at most K. For
each basis choose one subgraph of its fundamental exchanges in
each scope, of induced matching number at most t. Every exchange
is included with total weight at least one. K and t are constants.
The graphs can depend on the full basis. All combinatorial searches
are free. We minimise, breaking ties publicly.

One obstacle is that a random sample of scopes may miss many
exchanges. We will only have to find a constant fraction of a
**fixed matching** in expectation, and can lose a small fraction
of the entire ground. We use [recursive rival discovery](../rivals/RIVAL_RECURSION.md#the-more-general-repeated-key-theorem)
to handle a matching chosen after the algorithm has run.

## The tester we need

Suppose V labels use m distinct keys, x = V/m ≥ 1. Each occurrence
has a public tie priority within its key. For any fixed matching J
of exchanges at the actual optimum our comparison algorithm outputs
a binary tree on the labels with expected score at least

    (|J| − V/512)/(8K).

Score counts how many of those pairs we can route simultaneously
through the tree with k = O_{K,t}(1+x) gap prices per directed edge.
A route uses nondecreasing prices from source to target, all
separating the two weights in the strict occurrence order. The
[tree equivalence](../trees/TREE_SLOTS.md) lets the scorer use
extra true inequalities. Only the tree has to be found. Its
construction costs

    O_{K,t}(V log₂(2x)/√x)

expected comparisons. In particular for L = 512 + ln x the cost
is O(V/L²) and ln(2+k) = O(x/L).

For two orders use a [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
at the first optimum. The second order can split copies arbitrarily.
When the answers differ by more than V/192 winners, the score is at
least a constant times V in expectation. Restrictions of the scope
data work on minors by basis lifting, and transposition works in
the dual. Thus the repeated-key theorem with exponent one gives
exact expected O(V/L) comparisons. In particular m = V gives
the ordinary linear bound. This application uses both the proxy
recursion on fewer keys and the repair recursion on fewer labels.
Merely repeating a linear-cost tester would lose a logarithm.

## 1. Split the workload

Use the [first incident ticket](SCOPE_PRICES.md#without-a-bound-on-the-traces)
rule. Independently assign each label a fair source or target
role. For analysis keep only correctly assigned edges in the
graph of each assigned scope, restricting its two sides by role.
These are induced restrictions. Each pair of J survives with
probability at least 1/(8K). Condition on these choices and call
the surviving matching F. The scopes are now disjoint.

Fix a small constant ε = 1/(32768K). We will lose in expectation
at most εV pairs at each of four steps. Choose a dyadic p between
ε/(2√x) and ε/√x. Sample each label independently with probability
p. On the sampled subgraphs run the joint price search from
[shared masks](SCOPE_PRICES.md#shared-mask-separate-chains) to form
a sorted chain C in each scope.

We can budget only O(m log₂(2x)) bits for the **whole basis**.
Indeed the winning counts per key determine it by
[count decoding](../repair/COUNT_REPAIR.md#from-counts-to-answers).
Among bases with those counts choose the least sum of public tie
indices. The real greedy answer uniquely minimises this sum because
one may use distinct integer key ranks scaled to dominate every
tie sum, then add the tie indices. The number of count vectors is
at most binom(V+m,m). The mask determines every graph.

For sample size s the other proposal bits and the two search
overheads are O_t(s), using shapes and ranks local to the sample.
Thus with a constant probe budget b the sampled edges all have
chain witnesses except at O_t((s+m log₂(2x))/b) sampled labels.
Since m log₂(2x) = O_K(pV), choose b to make the expected number
Z of these labels at most εpV/64. Cost is O_{K,t}(pV) in
expectation. Drop from F all pairs touching a chain label, at
expected cost ≤ pV ≤ εV. We keep sampled labels off the chains.

## 2. Why the gaps are safe

In any one scope take h fixed matching edges. Among their sampled
endpoints the induced graph contains a matching of size at least
ph/64 except with probability at most

    2 exp(−ph/256),        provided ph ≥ 4t.                 (1)

Indeed each pair independently has at least one sampled endpoint
with probability ≥ p. Keep one uniformly among those sampled on
each active pair. Except with probability exp(−ph/8) there are
r ≥ ph/2 active pairs. Conditional on their indices the retained
sides are independent fair coins. Join active indices if there is
a cross exchange in the scope graph in either direction between
their two pairs. A maximal matching of indices leaves at most t
unmatched, since otherwise their original pairs induce a matching
larger than t. Thus there are at least r/4 disjoint links. On
each fix a cross exchange before looking at retained sides. It
survives independently with probability 1/4. The elementary
binomial lower-tail bound gives failure probability at most
exp(−r/128) for retaining fewer than r/32 links. This proves (1).
The point is the factor p rather than p². The additional exchanges
need not belong to F.

Consider now any **open gap** of C, including the exterior gaps.
If h pairs of F lie entirely there, no sampled exchange among
their endpoints can have both chain witnesses. There is no chain
member between these endpoints. If (1)'s matching exists the gap
therefore contains at least ph/64 exceptional sampled labels.
Discard all h pairs from such gaps when h ≥ k₀, charging at most
64Z/p in total, with expectation ≤ εV.

The gaps are adaptive. For each possible first label of a gap
take the fixed suffix starting there. For each h ≥ k₀ test the
first h complete pairs of F in that suffix, in order of their
right endpoints, if they exist. This list depends only on the
input and F. A gap containing exactly h complete pairs selects
exactly this list. The expected total size of failed tests is
bounded by

    V ∑_{h≥k₀} 2h exp(−ph/256) ≤ εV

for k₀ = ceil(A/p²) and a sufficiently large constant A depending
on t,ε. Indeed the sum is O(p⁻² exp(−pk₀/512)) by geometric
summation. Take A ≥ 4t. Discard those failures too. Now fewer than
k₀ remaining matching pairs are internal to each gap. No test or
discard in this section is a step of the tester.

## 3. Describe all the slot bounds with a short message

A nonchain label's slot counts chain members below it. In the
scope graph restricted to nonchain labels give each source the
minimum slot of its neighbouring targets. Give each target the
maximum of its neighbours' source prices. Ignore isolates. On every
edge from a source of slot a to a target of slot b these prices obey

    a ≤ source price ≤ target price ≤ b.

Here is the saving. A chain of length c > 0 needs at most t(c+1)
**generators**, even when the scope is huge. At each successive
slot consider the source labels adjacent to any target so far.
Cover the newly reached sources with an inclusion-minimal set
of targets in this slot. Each selected target has a private new
source witness by minimality. They form an induced matching within
the slot. A witness also has no edge to an earlier selected target.

Send the two **unordered** masks of selected targets and witnesses.
The matching is unique. Any other matching would send a witness to
a target in a strictly later slot whenever changed, increasing the
sum of slot numbers. Decode the matching by search. For each
off-diagonal edge put the witness's own pair before the target's
pair. This partial order has width ≤ t since an antichain induces
a matching. Send a slot-respecting extension by naming one of at
most t current minima at a time, then the counts per slot in unary.
The first selected neighbour slot of every nonisolated source is
its true first neighbour slot. All the required prices follow.
With empty C all prices are zero.

Summed over disjoint scopes of positive chain length there are
at most 2ts generators. The two masks on V labels therefore need
O_t(s log₂(2V/s)) bits, taken as zero for s = 0. Use subset
indices, or the trivial V bits per mask when 2ts ≥ V/2. The
remaining bill is O_t(s). Including the global basis count code,
a public menu of log size D suffices with

    E D = O_{K,t}(pV log₂(2x)).

Use the actual chain lengths for the menu budget and Jensen's
inequality for the mask bill. All the choices above describe a
hidden record, never an input to the comparison algorithm.

## 4. Train briefly and batch the remaining comparisons

We need at most one forecast per label against its scope chain.
For a source of price j ask whether it is below chain member j+1.
For a target ask whether member j is below it. Use sentinels at
the ends. The correct record's answers are affirmative.

The usual sequential [weighted median search](../prices/CHAIN_PROBE.md#the-row-lemma)
on V rows could cost Θ(V) comparisons. Instead sample N = ceil(D)+1
rows uniformly with replacement from all V positions, using blanks
as needed. Train sequentially with probe depth d. After each row
give 2^d additional copies to records still unresolved on it.
The population at most doubles. For the correct record there
are at most (D+N)/d unresolved visits, even counting repetitions.

Choose uniformly one of the N states **before** a training row.
Freeze it. Use its weighted median probes on all V rows without
further updates. Conditional on a pre-row state, the next training
row is uniform. Hence the expected number of unresolved forecasts
for the correct record in the frozen batch is at most 2V/d.
Use only the chain, state and that row's own replies in the
probe rule. Choose d ≥ 2/ε. Delete affected matching pairs in
the proof, losing at most εV in expectation.

The training costs O_ε(D+1). The full batch requests every branch
of each row search, at most 2^d comparisons per row. On m keys
this costs O_ε(m log₂(2x)) expected comparisons by the
[set maxima bound](../../THEORY.md#verification-and-sampling) on pairs.
Public ties cost nothing. This proves the claimed tester cost.

## 5. Build the tree, then route in hindsight

For each nonchain source let u be its tightest certified upper
slot bound from the probes, default c. For a target let l be its
tightest certified lower bound, default zero. A surviving matched
edge satisfies

    a ≤ u ≤ l ≤ b.

Order each scope by these public bounds, **sources first on ties**.
Use a binary comb in that order, joining the combs arbitrarily
and attaching unused labels separately. This finishes the tester.

For scoring, a spine edge separates a prefix from the suffix.
Take j equal to the last bound in the prefix. Every request
crossing it goes forward and has u ≤ j ≤ l. If a < b route
through the gap just after chain member number max(a+1,j).
That index is j or j+1, lies between a+1 and b, and increases
weakly along the path. Thus at most two prices suffice on that
directed spine edge for all such requests. For a = b the entire
path along the spine is in bucket a. Use one constant private
price between the two labels. There are fewer than k₀ such
requests at any one bucket by the open-gap bound. On pendant
edges use the source rank and the target rank minus one, since
the requests form a matching. Use global occurrence ranks for
all gaps. The [routing lemma](../trees/TREE_SLOTS.md#the-exact-test)
therefore gives width k₀+2. The four losses total at most 4εV,
as required.

## Consequences and scope

The proof only used fixed assignments of the graphs given a basis
and the public data. A common preparation on each required input
may choose that data if it costs O(V/L²) expected comparisons on
repeated keys. In particular a bounded number of batches of O(V)
comparisons suffices. Conditional on the preparation the true
basis must admit the claimed cover with the specified graph rule.
For reversed dual inputs the same argument applies after reversal.
[Hidden shifts](SCOPE_PRICES.md#limits) still exclude any universal
fixed cover of bounded load and width. Constructing cheap adaptive
covers for all matroids remains open.

[SparseScopes.lean](../../LinearMatroid/SparseScopes.lean) proves
the triangular witness condition, uniqueness, first slot recovery,
the local comb cut alternatives and two charge inequalities. The
probability, coding and algorithmic arguments above are written
proofs. The recursive reduction has its own
[formal scope](../rivals/RIVAL_RECURSION.md#what-this-leaves-open).

Lean also checks the two anchor indices and their monotonicity,
and the arithmetic of frozen training given the uniform sampling
identity. [The finite check](../../scripts/check_sparse_scopes.py)
exhausts 13,824 three-by-three graph and target slot cases and
3,375 three-pair comb layouts with three slots.
