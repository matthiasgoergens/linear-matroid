# Keep any rows and pay only for suspended columns

Suppose many small groups of rows would separate if we could throw
away the other rows and a few columns. We can do exactly that.
We can even choose which groups to expose by describing just some
of the [closing times](#pricing-only-selected-blocks).

## A public test

Minimise with strict priorities. After any preparation take **any**
basis B. Its rows are b in B and its columns are y outside B. Keep
each exchange edge b → y unless the comparisons prove b cheaper
than y. In particular keep known improvements.

Choose S ⊆ B and J ⊆ E − B. Keep only rows S and columns outside J.
Write s = |S| and h = |J|. Partition the retained vertices into
blocks with no retained edge between blocks. For a fixed size cap a
one can maximise

    s − 3h

over all such choices with block sizes at most a, including the basis
and the polarity (dualise and reverse priorities together). This
search costs no weight comparisons. The empty choice scores zero,
using singleton columns. Larger blocks with cheap solvers work too.

**Reduction.** Pay for one local solve per block plus expected O(n)
comparisons. The expected sum of the two outstanding problem sizes
is at most n − (s − 3h)/2. Thus a linear expected score on every
minor after expected linear preparation, with expected linear total
local solve cost, gives exact expected linear comparisons. For a
fixed cap just sort each block. Search and rank computations can
be very expensive.

**Proof.** Temporarily contract C = B − S and delete J. The projected
basis is S and the fundamental graph is induced, by lifting swaps.
In each block A solve (M / (B − A)) restricted to A. Its rank is
|A ∩ B|. The union W of answers is the projected optimum by the
[one-direction argument](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block).
Indeed for a local winner x put U = (B − A) ∪ {cheaper labels in A}.
Every cheaper external column still present is spanned by U.
Its basis neighbours in A were proved cheaper than that column.
The other neighbours belong to B − A. Thus x raises rank over C
and every cheaper retained label together. Counting gives s winners.

Restore J while keeping C contracted. No rejected column can become
a winner since its cheaper predecessors still span it. Hence the
optimum on W ∪ J in M/C equals the entire optimum of M/C. Each such
winner wins in M too, since replacing C by just its cheaper members
can only help a greedy test. We never claim that C itself wins.

The core on W ∪ J has rank s and dual rank h. Solve a half-sample
of its reversed dual recursively and [filter](../sampling/SAMPLE_CUT.md)
all s+h labels. At most 2h survive in expectation. Each rejection
certifies an original winner in this polarity. Fix these decisions
and recurse on the remaining original labels. The expected child
sizes sum to at most

    (s+h)/2 + n − (s+h) + 2h = n − (s−3h)/2.

At h = 0 just fix W. For the recursive claim one can truncate at
depth d and sort at the leaves. Expected mass decays geometrically,
so the limit terminates almost surely and has linear expected cost.
The [majority criterion](MAJORITY_CORE.md) also applies directly
to U = W ∪ J with margin s − h under its hypotheses.

## A simultaneous obstruction

Use the [record prior](../entropy/DECISION_PRICE.md) with ratio R.
After C₀ expected preparation comparisons, let Z be the maximum
**s − 35h** with cap a in either polarity. If all local solves cost
at most L(a) expected comparisons per label, then

    R E Z ≤ 2(C₀ + O(n) + n L(a)).

Indeed take the public maximiser and sample at 1/18 instead. The
conditional sample solver costs at most 9R per sampled label and
at most 18h survive in expectation. Charge R per expected certified
decision as in the linked proof. The net charge divided by R is
s+h − 18h − (s+h)/2 = (s−35h)/2.

Consequently, if R diverges, C₀ = o(nR) and L(a) = o(R), then
simultaneously for every basis, polarity, row subset and suspension,
the number of rows in components of size ≤ a is ≤ 35h + Z,
where E Z = o(n). Simply drop every row in larger components.
Even counting components with ≤ b **rows** instead costs at most
bn/a extra rows, since fewer than n/a components exceed a labels.
One can take a growing and b = floor(√a). Sorting suffices for
log a = o(R), and the [general bound](../general/FLOOD.md) allows
much larger a.

## Pricing only selected blocks

Use the hidden [closing process](../general/SEAL.md#1-describe-the-hidden-partition)
at the true optimum G with threshold a. Choose **any subset** of
closed blocks. Count m winners in those blocks and all terminal
blocks. We need only protect edges from selected winners to their
own trigger or to another block. Terminal winners have no crossing
edges. Each protected edge x → y from block i satisfies

    x cheaper than trigger i,     trigger i no dearer than y.

Send G, the block forest degrees, trigger mask and selected mask
in O(n) bits as in SEAL. Send the gap immediately before each
selected trigger, indexed by its block. Give each selected winner
its block gap and each column the maximum gap offered by protected
edges into it, default zero. All unused rows may have price zero.
The [price search](../prices/PRICE_CHAIN.md) only needs the price
inequalities on protected edges. No actual message is supplied.
Enumerate all messages up to the bit budget D as a menu.

After O((n+D)/ε) comparisons all protected edges except those
meeting ≤ εn exceptional labels are proved forward. For the
existence proof take B = G, drop exceptional rows from the counted
rows and suspend exceptional columns. Every retained component
has size ≤ a. Indeed the trigger has no retained incident edge
from its own block, and removing it leaves small components.
All crossing edges from retained rows have disappeared. This gives

    Z ≥ m − 35εn.

The public search needs neither the exceptions nor the hidden
partition. It can choose a completely different basis. Run both
polarities for a factor of two if needed.

**Consequence.** On the hard sequence above, even the maximum m
over messages of length D = o(nR) has expectation o(n). Choose ε
tending to zero sufficiently slowly. In particular terminal blocks
and closed blocks with at least log₂ n winners together carry o(n)
expected winners. There are at most n/log₂ n such closed blocks,
so plain absolute ranks suffice in O(n) bits. More generally the
same holds at any threshold k with log n / k = o(R). This is a
statement about winner mass, not the number of blocks.

## Avoiding interleavings

Two options further reduce the bill.

* On the selected blocks draw an arrow i → j for every crossing
  exchange between them. Trigger ranks increase along arrows.
  Send the subset of occupied ranks in n bits and code their order
  by [forest differences](../prices/PRICE_DIFFERENCES.md#1-differences).
  For t selected blocks and c forest roots the additional cost is
  O(n + c log(1+t) + Σ log(1+jump)), using differences of indices
  among selected triggers. One may also use reachability through
  unselected closed blocks.
* Alternatively fix public, possibly overlapping supports of total
  size O(n) after preparation. Require each still unproved protected
  edge to have both endpoints together in some support. For each
  support U and each selected block i with a winner there, send
  the count of labels of U cheaper than trigger i. The trigger
  itself need not be in U. Use these local gaps exactly as above,
  taking maxima over protected edges internal to U. No assignment
  of edges to supports is needed. Apply the [joint price search](../prices/ONLINE_MERGE.md#if-the-supports-themselves-are-public)
  with all gap messages in one menu. Its tree and rank overhead
  is linear in total support size. Exceptional occurrences cost at
  most as many exceptional labels. In particular absolute local
  gaps cost O(n) bits whenever Σ_U t_U log(1+|U|) = O(n), with t_U
  the number of represented selected blocks. This pays nothing
  for the relative order of triggers used in disjoint supports.

A linear mass m at linear bit cost and fixed cap on every input of
every minor would suffice. We have no universal guarantee of that
kind. The unresolved step is finding enough cheap groups.

[Lean](../../LinearMatroid/RowBlocks.lean) checks local lifting and
restoration given spanning supports, local tests and the rank count,
plus the child-size and exception arithmetic. The probabilistic,
encoding and asymptotic arguments here are written proofs.

[Paying for individual paths](../prices/PATH_TOLL.md) applies this test to interval components and permits early stops on expensive paths.
