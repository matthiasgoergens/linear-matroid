# Erase one donor to compare correlated and independent samples

The [switch theorem](MASK_SWITCH.md) gave a product-sampling bound
that grew with the maximum block size. We can remove that dependence
and preserve the original winner marginals in the repaired basis.

## A sampling inequality

Partition a finite ground set into N positive-size blocks. A row is a
random subset with any joint law across blocks. Compare two experiments.

* **Fresh.** For each block take its part of a fresh independent row.
* **Shared.** Draw k independent rows once. Each block independently
  chooses a uniform donor among them and takes its part of that row.

For a monotone submodular function F let W be the sum over blocks of
the expected gain from adding that block's random subset to the empty
set. For every positive k,

    E F(shared) − E F(fresh) ≤ W / √k.                          (1)

This is a one-sided inequality. The proof does not estimate total
variation between the two samples. Even a large block with exponentially
many possible outcomes only enters through its expected gain.

### Proof

Choose disjoint uniform sets of i fresh and j shared blocks, leaving
the rest empty. Write f(i,j) for the mean value. In the same experiment
erase any contribution from shared blocks that chose donor 1. Write g
for the resulting mean and d=f−g. Diminishing returns gives

    0 ≤ d(i,j) ≤ j W/(Nk).

For i+j < N, choose one more uniform unused block. In computing its
expected gain as a shared block we may designate its donor as 1 by
symmetry. Erase the other contributions from donor 1 before adding
this block. This increases its marginal gain weakly, and now its
contents are independent of everything retained. Thus

    f(i,j+1) − f(i,j) ≤ g(i+1,j) − g(i,j),

or equivalently

    f(i,j+1) − f(i+1,j) ≤ d(i,j) − d(i+1,j).                    (2)

Put A(T)=f(0,T)−f(T,0). Sum (2) over the strip N−h ≤ i+j < N for
an integer 1 ≤ h ≤ N. On the left each diagonal telescopes to A(i+j+1).
On the right each fixed j telescopes to at most j W/(Nk). Hence

    ∑_{r=0}^{h−1} A(N−r) ≤ (N−1) W/(2k).

Removing r uniform blocks reduces the shared value by at most r W/N
in expectation and cannot increase the fresh value. Consequently

    A(N) ≤ W ((N−1)/(2kh) + (h−1)/(2N)).

Take h=⌈N/√k⌉ to prove (1). Summing over a strip is important.
A(T) can have either sign, so the sum over the entire triangle
does not suffice for the endpoint estimate.

## Application to arbitrary matroids

Use the prices a, mask threshold t and slack f from the
[switch theorem](MASK_SWITCH.md). Let G be any random basis,
p its vector of inclusion probabilities, s the mean slack of G,
and Z the fresh product of its block laws. Write W₀=∑ aₓ.

**Theorem.** There is a coupling of Z to a basis P with
Pr[x ∈ P]=pₓ for every label, satisfying for every k=2^h

    E dist(Z,P) ≤ 48 max(0,2h−1) s/t + W₀/√k.                 (3)

The coupling can be chosen to minimise expected distance, independently
of k. In particular for 0 < ε < 1 the bound is

    ε W₀ + O((1 + log₂(1/ε)) s/t).

No bound on block size or number is required. If s=0 we get zero
distance by letting k grow. For positive s and W₀ the resulting
bound is O((s/t) log₂(2 + W₀t/s)), also bounded trivially by W₀.

### Why preserving the marginals costs no extra factor

Let Y be the shared sample from k independent copies of G.
Conditionally on the table, independently permute the rows of each
block and choose a single uniform output row. Its target has law Y.
Repair the whole table by the switch theorem. Its repaired output row
has marginals p by column conservation and mean distance at most the
first term of (3).

For either target X=Y or Z, maximising expected weighted overlap
2a(X ∩ P) over couplings with basis marginals p is a finite linear
program. It is feasible by independent sampling of G. Its value is

    inf_y [ E H_y(X) − y·p ],
    H_y(X) = max_{basis B} [ y(B) + 2a(B ∩ X) ].

Indeed introduce multipliers y for the required marginals, then
maximise separately at each target. Finite LP duality gives equality.
The minimum distance equals 2a·p minus this value.

For every real y, H_y is monotone submodular in X. Use the greedy
rank integral for scores yₓ+2aₓ1[x ∈ X], starting at a common lower
bound on the scores. At each threshold the integrand is the rank of
a fixed set union the intersection of X with a fixed set. The offset
is independent of X. A single block contributes at most twice the
price of its selected labels. Therefore (1) costs at most 2a·p/√k
uniformly in y. Taking infima transfers the coupling bound from Y to Z.

Apply the same transfer to the complements in the dual matroid,
starting from the complemented shared coupling already constructed.
The distance is unchanged and the surcharge is now 2a·(1−p)/√k.
The smaller surcharge is at most W₀/√k, proving (3).

This proof only needs a bound for repairing shared samples. It leaves
the logarithmic cost for arbitrary prescribed table permutations open.
It also leaves open how to infer the real block subsets from comparisons.
The coupling guarantees the right one-label marginals, not the original
joint distribution of optimal bases.

## Verification

[Lean](../../LinearMatroid/Donor.lean) checks the finite strip telescoping
and endpoint reduction from (2), a uniform upper bound on d and a
lower bound on the last h diagonals. Using the uniform bound W/k
and the weakest of those diagonals gives 2W/√k by the same choice
of h. The sharper constants, probabilistic inequalities and LP
application above are written proofs. [Exact tests](../../scripts/check_donor.py)
enumerate assignments and donor draws on small instances.
