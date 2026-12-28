# Keeping the two witnesses together

[One outsider cannot be the sole suspect twice](SELF_WITNESS.md).
Two minimum searches identify whole groups with at most one mistake.
A directed cycle is necessary for the general matching to fail.

The [window test](WITNESS_WINDOW.md) supplies a pair (x,z) at an
outsider y. Projecting onto two lists can combine unrelated pairs.
Here we keep the relation itself, still in expected linear comparisons.
There are two prices for doing so. The benchmark uses a larger constant
mistake penalty, and the algorithm may keep a witness the benchmark
wanted to discard. We quantify the latter cost by a geometric sum.

## First try this simple version

Use the same transcript P, guess p with minimum basis H, true order q
with basis G, precedence F and tie orders b_z as in the window test.
For each y outside H list its row ancestors in F that are dearer
than y, **dearest first**. Call this hidden list Z_y. A pair (x,z)
is active at y if it passes the public window test, z belongs to Z_y,
and x is dearer than y. We omit the further necessary test x ≤ z.

Find just the first entry z of each nonempty Z_y. This takes one
[set maxima batch](../../THEORY.md#verification-and-sampling) including y.
Run [bipartite cover](PIVOT_DESCENT.md) between rows and outsiders,
with row cost 1 and outsider cost k, using **only** the public partners
x of this particular z at y and testing y < x. Keep all uncovered rows.

Why can we use this same z even after discarding rows? Apply the
window injection to **all of H** and restrict the resulting matching
to the retained mistakes. Each has a distinct covered outsider.
The expected score |W| − k|W − G| is therefore at least |H| minus
the minimum cover cost minus εn, in expected O_{k,ε}(n) comparisons.
Here and below we also return an upper bound on errors valid on every run.

## Allow some second witnesses to be discarded

Fix an integer penalty k ≥ 1, 0 < ε ≤ 1 and a marking probability
0 < p₀ ≤ 1. Let n be the ground-set size. For any two sets L,R ⊆ H
write B_y(L) for the entries z of Z_y having **some** active partner
x outside L. Give y the following price.

* If B_y(L) contains an entry outside R, pay 1.
* Otherwise pay the probability that the **first marked entry** of
  Z_y belongs to B_y(L), marking rows independently with probability p₀.
  In symbols this is the sum of p₀(1−p₀)^(i−1) over its bad positions
  i, starting at one. An empty sum is zero.

Let B(L,R) be the sum over outsiders. In particular the second case
costs at most p₀ times the number of bad entries, even if the list
itself is long.

**Theorem.** Choose a rational 0 < δ ≤ ε/8, say δ = 1/ceil(8/ε),
and set C = k/δ. In expected O_{k,ε,p₀}(n) weight comparisons we
can return W ⊆ H and d ≥ |W − G| with

    E[|W| − k d] ≥ |H| − min_{L,R} (|L| + |R| + C B(L,R)) − εn.

The minimum can depend on the entire hidden input. No bound on the
number of compatible pairs is needed. We continue to allow arbitrary
unweighted computation. One can run the simple version and the
previous projected test as well, retaining the best certified score.

For example, suppose on two bases of size r we can prepare P and the
guess in expected linear comparisons, and there exist L,R costing
at most (1−γ)r rows in expectation. Suppose all but o(r) outsiders
have B_y(L) ⊆ R, and on those good outsiders the expected total
number of bad entries is O(r). Take k = 96, ε = γ/8, then p₀ a
sufficiently small constant. The theorem gives positive linear expected
score for all sufficiently large sizes, enough by [noisy repair](NOISY.md).
This is a sufficient condition. We do not know such a preparation
for every matroid.

## Short lists shared by all subsequent choices

Mark rows once, sharing the marks across all lists. Read each Z_y
through its first mark or its end. Stop after D entries, declaring
overflow if there are more and none of the first D is marked.
Choose a fixed D ≥ 1 with k(1−p₀)^D ≤ ε/8. Use D+1 batched maxima
rounds, omitting previously read entries per list. Expected overflow
cost is at most εn/8 by linearity. Ignore overflow lists and count
each as one possible error.

For nonoverflow y, create a slot (y,z) for each entry read. A round
chooses row deletions L,R and pays a bit u_yz if necessary so that
for every active pair in these slots

    x in L   or   (z unmarked and z in R)   or   u_yz = 1.       (1)

For any fixed benchmark L,R, the expected number of outsiders needing
any payment is at most B(L,R). Indeed in the second case only the
first marked entry could require payment. This is **one** charge per
outsider, regardless of how many slots it has.

## How to buy the bits without learning the graph

Give the slots at each nonempty y positive rational weights λ_yz
summing to C. Approximately minimise

    |L| + |R| + Σ λ_yz u_yz.                                   (2)

Use the [bridge construction](WITNESS_CUT.md) with one bridge per
slot. Both ends cost λ_yz. Its first end is adjacent to each active
first row x, via the proposed comparison x < y. The second end is
adjacent to the right copy of z by a permanent edge. For marked z
force the second end selected instead. Forcing it is equivalent to
paying its cost up front and removing it and its incident edges.
Give both ends the key of y and propose the opposite of their public
tie order on the bridge. The right incidence proposes z < y, already
known wrong since z belongs to Z_y. Thus all edges are ordinary
comparison proposals. Paying for both ends sets u_yz = 1. Subtracting
the compulsory Σ λ_yz gives exactly the minimum of (2). Indeed for
fixed L,R select just the forced ends and fill any uncovered bridge
with one end.

Use the near-minimum bipartite cover with expected additive error
at most εn/16. Indeed the optimum before subtraction is at most
(1+C)n by selecting all left rows and second ends. A constant relative
tolerance suffices. There are only constantly many possible rational
weights for fixed parameters in the procedure below. Clear denominators
and use [unit twins](WITNESS_CUT.md) with complete edge blowups,
as usual. Each round costs expected O_{k,ε,p₀}(n) comparisons.

## Charge an outsider once

For T rounds start each slot with weight one, normalise to total C
per outsider before (2), and multiply its unnormalised weight by
1+η whenever it pays. Let l_x,r_z be row deletion counts and h_y the
largest payment count among the slots at y, zero for no slots.
For rational η in (0,1) and sufficiently large constant T,

    C h_y ≤ Σ_rounds Σ_z λ_yz u_yz + ε T/16.

Indeed the log total unnormalised weight is at least h_y log(1+η)
and at most log D + η Σ λ_yz u_yz / C. Use log(1+η) ≥ η−η²/2
and choose C(η/2 + log D/(ηT)) ≤ ε/16. Take T a multiple of the
denominator of δ. Conditional on the marks every round competes
against the same fixed L,R, paying at most C per outsider needing a bit.
Averaging also over marks gives

    E[(Σ l + Σ r + C Σ h)/T] ≤ |L| + |R| + C B(L,R) + εn/8.     (3)

## Round and certify

Set s = δT. Take t uniform in 1,…,T−s and c = T−s+1−t.
Keep x when l_x < t and r_x < c. For the proof, supply scores
from the larger set S of all marked rows and all rows with r_x < c.
Apply the window injection to S and restrict to retained mistakes.

At any nonoverflow partner y the dearest row z in S preceding y
in F must be in a recorded slot. It beats y and cannot be later
in the list than the first marked row. By (1),

    T ≤ l_x + (0 if z marked else r_z) + h_y.

The first two terms sum to at most T−s−1. Thus h_y > s. Return
as d the number of overflows plus the number with h_y > s.
One may use the best threshold since no comparisons are needed.

Expected discarded rows are at most (Σ l + Σ r)/(T−s). The error
bill excluding overflow is at most C Σ h/T. Use (3), and observe
the minimum benchmark is at most n by taking L = H. The total excess
over that minimum is at most n times

    (δ + ε/8)/(1−δ) + ε/8 ≤ ε.

## A separation even for the simple version

Modify the [two-group family](WITNESS_WINDOW.md#a-single-late-column-changes-the-bound).
Use two rows h₁,h₂ instead of h. Replace c by two columns

    cᵢ = hᵢ + sum of Dᵢ + sum of the opposite E group.

Keep P, placing both new columns in the old position of c in q.
The two bases now have size 8a+2. The copies and u columns recover
all E and D rows, then c₁,c₂ recover both h rows.

The projected K' equals rank for k ≥ 4 **for any tie orders**.
For each g in Dᵢ and e in the opposite E group, contract cᵢ, all
rows except e,g and also uᵢ. This gives a legal parallel pair e,z_g.
For any second witness in Eᵢ the only weak successors in that prefix
are the witness itself and uᵢ, both forced before z_g. Thus the pair
passes the window test. As before pack the two E groups in opposite
roles three rows per z_g, and pack g in both roles there after uᵢ.
Pack hᵢ in both roles at cᵢ by contracting all other rows.

But the first entry of Z at z_g is g itself. Put the c columns last
in the tie orders. The window at g forbids cᵢ, leaving no way to
exchange an E row with z_g. After discarding the 2a+2 non-E rows
only u₁,u₂ can charge the E groups. This certifies at most two errors
on 6a rows. The example separates the benchmarks for the stated P.
Other preparations or a suitable fixed red order can also solve it.

## Scope of verification

[Lean](../../LinearMatroid/MarkedWitness.lean) proves the rounded error
certificate, using the strengthened [window injection](../../LinearMatroid/WitnessWindow.lean)
that now returns maximality of z explicitly. It assumes the prefix
condition and the summed vote inequalities. The marking, cover oracle,
regret, averaging and family arguments are written proofs.
[Finite checks](../../scripts/check_marked_witness.py) test the certificate at every
threshold on random feasible votes and verify the binary rank examples.
