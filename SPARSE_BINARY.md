# Cocycle rounds on sparse binary matroids: one Borůvka step, then a stall

Status: measurements by an independent reviewer plus three short
lemmas. Nothing is formalised in Lean. No linear bound is claimed.

The family: binary matroids given by a matrix with 3 ones per column
and rank r ≈ n/2. Model as everywhere: structure free, comparisons
cost.

## Lemmas

1. **Cocycle minimum** (standard, ~99%). In any matroid the minimum of
   a nonempty union C of cocircuits is in the minimum basis. If W is
   contained in the minimum basis of M, that basis is W plus the
   minimum basis of M/W, and cocycles of M/W∖D are c∖D for cocycles c
   of M disjoint from W. So the minimum of any such cocycle is a new
   winner.
2. **Multiplicity bound** (~99%). If k nonempty cocycles cover each
   label at most t times, they give at least k/t distinct winners for
   at most t·m − k comparisons on every order. This is a Borůvka step
   whenever Ω(rank) cocycles of bounded overlap exist: the given
   3-sparse rows (t = 3), and vertex stars of graphs (t = 2).
3. **Obstruction** (~95%). If every cocircuit of N has size at least
   g, any set of cocycle-minimum queries yielding k winners costs at
   least k(g − 1). So a Borůvka step needs g = O(m/rank). U(m/2,m)
   and dense random binary matroids admit none.

## What happens after the first round

The simulator keeps a basis of the cocycle space of the current
minor, queries the lightest basis cocycles, contracts the winners and
re-sparsifies by greedy pair reduction. Pair reduction only gives
upper bounds on the lightest cocycle.

Round 1 yields 0.47–0.54·r winners for about n comparisons. Then:

| comparisons / n | rank left / r | lightest basis cocycle | median |
|---|---|---|---|
| 1.0 | 0.48–0.53 | 2 | 6 |
| 1.75 | 0.29–0.35 | 2 | 11–12 |
| 2.4 | 0.20–0.26 | 9 | 20–29 |
| 3.0 | 0.16–0.20 | 14–21 | 35–58 |
| 4.2 | 0.12–0.14 | 38–45 | 85–129 |
| 5.3 | 0.10–0.12 | 76–93 | 149–204 |
| 7.8 | 0.076–0.088 | 195–262 | 303–504 |

The lightest cocycle at rank fraction ρ grows roughly like ρ^(−3) to
ρ^(−4), and is the same at n = 2,000 and n = 4,000. So reaching rank
ρ·r costs C(ρ)·n with C ≈ 3, 5.5, 7.5 at ρ = 0.2, 0.1, 0.08: linear
for each fixed ρ, but **rank does not fall geometrically**. With
cocycle size capped at 12 the rounds stop at 0.27–0.30·r after 2n;
with cap 30 at 0.17–0.19·r after about 3n. These fractions do not
move from n = 1,000 to 16,000.

Heuristic reason (not proved): cocycles of M/W are row sets meeting
every contracted column in 0 or 2 of its rows, a homogeneous 3-XORSAT
system. Small solutions are local trees below the 2-core threshold
(about 0.82) and stop existing in the core above it, which predicts a
stall near rank fraction 0.18.

## Two-phase algorithm

Sparse rounds while cocycles are at most the cap, then pruned pivot
quicksort on the residual minor. Mean total comparisons / n:

| order | cap | n = 1000 | 2000 | 4000 | 8000 | 16000 |
|---|---|---|---|---|---|---|
| random | 0 | 2.5 | 3.6 | 2.9 | 4.3 | 2.9 |
| random | 12 | 3.7 | 4.6 | 3.5 | 3.7 | 4.8 |
| vertex | 0 | 7.1 | 8.3 | 9.1 | 10.5 | 11.2 |
| vertex | 12 | 3.6 | 4.1 | 4.4 | 3.8 | 4.7 |
| vertex | 30 | 4.4 | 4.3 | 4.4 | 4.1 | – |
| vertex, blocks of 8 | 12 | 3.4 | 4.3 | 4.6 | 3.4 | – |
| vertex, blocks of 64 | 12 | 4.1 | 4.2 | 4.5 | 5.3 | – |
| after-partner | 0 | 4.3 | 4.7 | 5.7 | 6.1 | 4.7 |
| after-partner | 12 | 4.9 | 4.8 | 4.7 | 4.5 | 5.0 |

Pivots alone grow by about 0.8n per doubling on vertex orders. The
sparse phase removes that growth to within noise (±0.6; the largest
sizes are single runs). A drift of 0.2–0.3n per doubling cannot be
excluded. **Not established as linear**, and no adversarial order
was built against this algorithm itself.

Why there is no proof: a KKT-style recursion would have to pay C(ρ)
again in every sub-instance, and sampled minors are not 3-sparse. A
proof would need a bound on pivot cost on the residual in terms of
its cocycle-size profile.

## Is 3-sparsity a restriction?

Every binary matroid M is a minor N/X of a 3-sparse N on
n + O(nnz) labels, nnz the number of ones in a representation of M
(replace a heavy column by a chain through new rows; by hand, ~90%).
Giving X the lowest weights reduces M to N. So O(n) for all 3-sparse
binary matroids is equivalent to O(n + nnz) for binary matroids. That
covers graphs and sparsely representable matroids, not all binary
matroids: by counting, a generic M needs N = Ω(n²/log n).

## Not verified

Phase 2 uses the pruning of the earlier simulator, which uses the
true partner position β; the new simulator has no mutation tests;
no short-circuit search beyond parallel pairs; the XORSAT explanation
and "dense residuals are easy" are heuristics.
