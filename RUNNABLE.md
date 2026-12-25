# The O(n log log n) bound as a program

Model as elsewhere: the matroid is known, structural computation is
free, only comparisons of weights cost, the answer is always correct
and the cost is an expectation over the algorithm's coins on each
fixed input.

**Status.** There is now an explicit algorithm with expected
O(n log₂(2 + log₂ n)) comparisons on every matroid and every order:
[SPLIT_CODE.md](SPLIT_CODE.md), by Codex. It uses no prior, no minimax
and no analytic constants. Its only randomness is a sample of anchors.
This note records an independent reading of the proof, an independent
executable ([run_split_code.py](run_split_code.py)) and a Lean
implementation whose answer is machine-checked correct
([SplitRun.lean](LinearMatroid/SplitRun.lean)). The comparison bound
is a written proof, not formalised. The structural computation is
exponential, so the program runs only at small sizes. It is not
deterministic and not linear.

Section 5 keeps the earlier findings about the channel proof, which
this supersedes as a route to a program.

## 1. The algorithm

Take k = ⌊n/L⌋ random anchors, L = ⌈log₂(n+1)⌉, and sort them. Let
R(x) be the number of anchors at or before x, an H-bit word,
H = ⌈log₂(k+1)⌉.

**Client.** Split the current minor into components. A component of
size at most H, or one at depth H, is set aside. Otherwise ask for
the next bit of R(x) for each of its labels, and recurse on the
restriction to the zero side and on the contraction of the zero side.
At the end sort each set aside and run greedy in its minor.

**Counting.** For a fixed sorted sample the client can produce at
most 2^B transcripts, B = 5n + n⌈log₂(H+1)⌉. The proof describes a
transcript by the optimum G, the degrees of one minimum spanning
forest of the exchange graph at G for a potential that reads the
anchor bits in base four, one common-prefix length per forest edge,
and one bit per queried component.

**Simulator.** Keep a weight on every candidate transcript. When the
client asks for a bit of x beyond what is cached, walk down x's bit
tree towards the heavier side while more than half the weight still
continues, and test membership of R(x) in the interval reached. A
miss removes more than a quarter of the weight. On a hit, candidates
that stop at or above the interval are halved. Either way the weight
falls by a quarter, and the true transcript is halved at most once
per label. This gives at most 3(n + B)/log₂(4/3) comparisons for all
requests, on every input and every sample.

**Sorts.** A set aside has at most H labels or lies in one cell of the
sample. The expected cell size is at most 1 + 2n/k, so the sorts cost
O(n log₂(2L)) in expectation. This is the only place the sample needs
to be random.

## 2. Independent check of the proof

I read SPLIT_CODE.md line by line and re-derived each step: the gap
separation for the base-four potential (crossing gaps at least
n·4^t − A + 1, internal gaps at most A + n − 1, with A = n(4^t−1)/3),
that every minimum spanning forest therefore spans the induced
components at every depth simultaneously, that the induced graphs are
the exchange graphs of the client's minors, the decoding of every
requested bit, the two cases of the simulator and the once-per-label
discount. I found no error. A second, independent adversarial audit
is recorded in AUDIT_POLYLOGLOG.md (audit 24).

One point worth stating explicitly: the set of candidates the solver
enumerates is the set of all runs of the client under arbitrary bit
answers with the anchors' own words forced. Every such run is
realised by some order, so the count 2^B applies to it, and it
contains the true transcript without the solver knowing the order.

## 3. Executable check

`uv run python run_split_code.py`. Binary matroids, exhaustive
enumeration of candidates, exact rational weights. Every run asserts:

- the answer equals greedy;
- the number of candidates is at most 2^B;
- the true transcript is never dropped and is halved at most once per
  label;
- after m uncached requests the total weight is at most (3/4)^m of
  the start;
- the simulator uses at most 3(n + log₂ #candidates)/log₂(4/3)
  comparisons;
- the logged comparisons certify every label in the sense of
  section 4.

| Matroid | n | k | H | candidates | simulator | sorts | total | n log₂ n |
|---|---|---|---|---|---|---|---|---|
| K4 | 6 | 2 | 2 | 101 | 8.7 | 2.4 | 12.1 | 16 |
| Fano | 7 | 2 | 2 | 320 | 11.2 | 4.0 | 16.2 | 20 |
| K5 | 10 | 2 | 2 | 10,067 | 18.4 | 7.5 | 26.9 | 33 |
| staircase | 10 | 2 | 2 | 9,282 | 17.2 | 5.9 | 24.1 | 33 |
| staircase | 12 | 3 | 2 | 24,950 | 21.7 | 4.5 | 28.8 | 43 |
| dense, rank 6 | 12 | 3 | 2 | 35,064 | 23.2 | 6.3 | 32.2 | 43 |
| dense, rank 7 | 14 | 3 | 2 | 351,934 | 28.8 | 8.5 | 40.0 | 53 |

Mean comparisons over random orders and samples. These sizes say
nothing about growth: H = 2 throughout, and the number of candidates
already limits n to about 14. They show only that the program is
correct and stays inside the proved bound.

## 4. Lean

- [Runnable.lean](LinearMatroid/Runnable.lean): a pivot solver with
  loop and coloop pruning. `run_correct`: exact for every pivot rule.
- [Certified.lean](LinearMatroid/Certified.lean): run any comparison
  strategy, log its comparisons, and accept its answer only if every
  label has a witness: a loser is spanned by labels cheaper by a chain
  of logged comparisons; a winner is not spanned by all labels not
  dearer by such a chain. Otherwise fall back to the pivot solver.
  `certified_correct`: exact for every strategy.
- [SplitRun.lean](LinearMatroid/SplitRun.lean): the algorithm of
  section 1 as an executable Lean program (client, candidate
  enumeration, discount simulator, sorts), run through the checker
  with witnesses read off its own log. `splitSolve_correct`: the
  answer is the greedy optimum for every sample.

- [Discount.lean](LinearMatroid/Discount.lean): the discount
  simulator as an abstract machine (one weight per candidate, one
  cached prefix per label). `step_mass`: every uncached request leaves
  at most 3/4 of the weight. `step_truth`: the true candidate is never
  dropped and is halved only when its label becomes covered.
  `unit_bound`: with at most 2^B candidates and n labels, the number m
  of uncached requests satisfies 2⌊m/5⌋ ≤ B + n. Each uncached request
  costs at most three comparisons.
- [SplitBound.lean](LinearMatroid/SplitBound.lean): about the
  simulator that actually runs. `simAsk_response`: one request returns
  the actual bit, is one machine step if the cache was too short, and
  costs at most three comparisons then and none otherwise.
  `split_play_budget`: playing the client's request tree costs at most
  (15(B + n) + 24)/2 comparisons when the tree has at most 2^B
  scripts. The loop over the tree, the continuation property and that
  the client asks each label's bits in order are Codex's proofs
  (ClientTree, ClientIndex, ClientBudget). Remaining hypotheses: the
  anchors are sorted, so that an anchor comparison answers a rank
  question (the sort itself is proved in
  [SplitSort.lean](LinearMatroid/SplitSort.lean), not yet joined), and
  the count of at most 2^B scripts (Codex's forest count, not yet
  connected to the client tree).

These theorems depend only on the standard axioms. In
`lake env lean SplitDemo.lean` the checker accepted the program's own
answer in all 180 trials (K4, Fano, a direct sum), so the fallback
never ran, and the Python runs assert the same property.

Not proved in Lean: the comparison bound for the executable (the
pieces are the simulator bound above, Codex's transcript count in
ForestCount.lean and SplitPayload.lean, and the expected cost of the
terminal sorts; they are not yet joined); that the certificate always
accepts (it is tested, not proved, and correctness does not need it);
that the greedy characterisation equals minimum total weight; that
the binary rank function used in the demos is lawful.

## 5. What is still missing

1. **Linear.** The split depths alone cost n⌈log₂(H+1)⌉ bits, and
   [CUT_BARRIER.md](CUT_BARRIER.md) shows that any algorithm whose
   transcript fixes every component cut needs Ω(n log log n). That is
   a barrier for this client, not for the problem: its hard instances
   have a fixed optimum and are solved in O(n) by verifying it. Its
   constants make it vacuous below about n = 2^(10^10).
2. **Deterministic.** The simulator is deterministic and worst-case.
   The sample is needed only so that cells are small. A deterministic
   choice of anchors with small cells costs about n log₂(n/s)
   comparisons for cells of size s, so it cannot simply be
   substituted. Replacing the terminal sorts by recursion is the
   natural route and is open.
3. **Efficient.** The solver enumerates up to 2^B candidates. Any
   weighting that gives the true transcript weight at least 2^(−B) of
   the total would do, so a product-form weight on descriptions whose
   subtree masses can be summed efficiently would make the algorithm
   polynomial. None is known.
4. **Formal.** The transcript count and the simulator bound are
   elementary and finite, so unlike the channel proof they are
   realistic targets for Lean.

## 6. The earlier route

Before SPLIT_CODE the bound was proved through a predictor for a known
prior (CHANNEL_RAMPS) and a finite minimax. As a program that route
fails: the minimax needs multiplicative weights over n! orders, the
posteriors are sums over orders and over 2^m masks, the trigger
constant has no value, and the explicit constants alone exceed
n log₂ n until log₂ n is in the hundreds. The restricted-prior
theorems (ANCHOR_INFORMATION with m₁ = 2²⁰, BRACKET at about 3.9·10⁵
comparisons per bit) are equally far from execution.
