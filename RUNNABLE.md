# What of the O(n log log n) bound can be run

Model as elsewhere: the matroid is known, structural computation is
free, only comparisons of weights cost, the answer is always correct
and the cost is an expectation on each fixed input.

**Status.** The O(n log log n) bound itself cannot be turned into a
program that runs at any useful size, and it has no deterministic
version. What can be run, and is now implemented in Lean with a
machine-checked correctness proof, is everything around the
non-constructive core: an exact solver, and a wrapper that makes any
predictor safe. Neither carries a proved bound below n log n on worst
inputs.

## 1. Where the bound stops being an algorithm

The headline proof has two layers (CHANNEL_RAMPS, STOPPED_PATHS,
SQUARE_REPAIR, BATCH_VARIANCE).

1. For a *known prior* on the orders, a predictor outputs a mask with
   few wrong bits at cost O(n log log n).
2. A finite minimax over all priors turns this into one randomised
   algorithm for every fixed order. Square repair then fixes the wrong
   bits and recurses.

Layer 2's repair and recursion are explicit and cheap. The rest is not:

| Step | Obstacle | Cost of a constructive replacement |
|---|---|---|
| Minimax mixture, one per minor | existence only; columns are all comparison trees | multiplicative weights over the n! orders; n at most about 10 |
| Posterior given a comparison transcript | weighted counting of linear extensions | up to n! per query |
| Posterior over masks in the Gaussian channel | 2^m masks per node, real arithmetic | exponential; no error analysis written |
| Choice of interval and scale | pigeonhole on expectations over Brownian paths | no closed form |
| Rule "predict iff g ≤ cT/B" | c is "sufficiently small", never given a value | none without redoing the analysis |

Two further facts settle the practical question.

- At sizes where the structural work is feasible (n about 10), sorting
  costs at most 22 comparisons, so nothing can be observed.
- The explicit constants alone (64n for the path simulator, a factor 4
  from the repair recursion) put the proved bound above n log₂ n until
  log₂ n is in the hundreds. The unspecified constants make it worse.
  A simulation of the local predictor at m ≤ 12 (AUDIT_POLYLOGLOG.md,
  numerical test 20) found no false inequality and confirmed that the
  mechanism is invisible at such sizes.

**Derandomisation.** The predictor's internal coins can be fixed by
averaging, because they are measured against a known prior. The
minimax mixture cannot: it is the step that converts "every prior" into
"every input". The repair samples are also drawn against a fixed
adversarial order. No deterministic bound below n log n for general
matroids is stated anywhere in the notes; the best deterministic
statements are O(n log(s+1)) with s = min(rank, corank), and
O(n + log(n!/|Aut M|)).

## 2. What is implemented and proved

[Runnable.lean](LinearMatroid/Runnable.lean) and
[Certified.lean](LinearMatroid/Certified.lean). The matroid is a rank
oracle on lists read as sets, with the three local rank laws as the
hypothesis `Lawful`. Weights are reached only through a Boolean
comparison oracle. The specification `Wins` is the greedy
characterisation: a label is in the optimum exactly when the cheaper
labels do not span it.

**Pivot solver** (`solve`, `run`). At a node with contracted set C and
live labels xs:

1. delete the loops of M/C; they lose;
2. remove the coloops of the remaining minor; they win;
3. choose a pivot p by any rule, split the rest around it with
   |zs| − 1 comparisons;
4. solve the cheap side in the restriction and the dear side after
   contracting the cheap side and p.

`run_correct`: for every lawful rank function, every strict order and
**every pivot rule**, the output is exactly the set of winners. A
fixed rule gives a deterministic algorithm, a random one a Las Vegas
algorithm. Steps 1 and 2 are the only place comparisons are saved.

**Certified strategies** (`Strat`, `certified`). A strategy is an
arbitrary comparison tree ending in a claimed answer with one witness
per label. The runner logs its comparisons. A checker accepts

- a loser x with a set Y, if every y in Y is cheaper than x by a chain
  of logged comparisons and Y spans x;
- a winner x with a set Z, if every z in Z is dearer than x by such a
  chain and x is not spanned by all labels outside Z.

The checker uses rank queries only. If it rejects, the pivot solver
runs. `certified_correct`: the answer is the set of winners **for every
strategy**. So a predictor from the headline proof, a randomised
set-maxima routine, or a heuristic can be plugged in unverified; it can
only change the comparison count.

Both theorems depend only on the standard axioms (`Audit.lean`).

What is *not* proved in Lean: any comparison bound; that `Wins` equals
minimum total weight (the classical greedy theorem); and that the
binary rank function used in the demo is lawful, which is why the demo
compares every answer with plain greedy.

## 3. Measurements

`lake env lean RunnableDemo.lean`, binary matroids, labels scrambled,
middle-of-list pivot. Small sizes; these numbers show orders of
magnitude only and say nothing about logarithmic factors.

| Instance | n | comparisons | n⌈log₂ n⌉ |
|---|---|---|---|
| staircase | 32 | 124 | 160 |
| staircase | 64 | 288 | 384 |
| staircase | 128 | 720 | 896 |
| dense random, rank about n/2 | 32 | 45 | 160 |
| dense random, rank about n/2 | 64 | 142 | 384 |
| dense random, rank about n/2 | 128 | 237 | 896 |

All answers agree with greedy. The staircase (BINARY_PADDING) costs
about as much as sorting, as expected: pruning never fires until the
cells are tiny. Dense random columns are cheap.

Guess-and-confirm through the certificate checker, with the naive
strategy that compares every outsider with its whole fundamental
circuit:

| Instance | n | guess | comparisons |
|---|---|---|---|
| staircase | 64 | right | 279 |
| staircase | 64 | wrong (8 adjacent swaps) | 566, including the fallback |
| dense random | 64 | right | 502 |

Confirming a correct basis this way costs the number of edges of the
exchange graph, which is quadratic in general. A linear expected
confirmation needs randomised set maxima; that can now be added as an
unverified strategy without touching the proofs.

## 4. What would make the bound runnable

In order of how much new mathematics each needs.

1. **Square repair as a strategy.** Explicit already
   (SQUARE_REPAIR): expected O(n + k log n (1 + log log n)) for a
   prediction with k wrong bits. Needs set maxima. No new mathematics.
2. **An explicit predictor with few wrong bits on every minor at
   linear cost.** This is the open problem in another form
   (PREDICT.md: no such predictor is known). The headline proof
   supplies one only through a prior.
3. **Removing the prior.** Any replacement of the minimax step by
   something computed from the input, for instance learning the needed
   statistics from samples of the order, would make the whole chain
   explicit. Nothing in the notes does this.
