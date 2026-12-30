# Two independent releases test for a productive batch

[A matching of intervening winners](NOMINEE_DRIFT.md) is forced when a batch produces few distinct nominees. Its expected shortfall costs at most two per group.

[Adaptive probes](PACKET_PROBE.md) — Two extra contractions can be chosen separately for each label after reading the other coins.

[Sampling whole blocks](../sampling/BLOCK_SPONSOR.md) certifies membership for
every later block release containing the sample. Fair coins leave
at most four times the mean cut cost in expected unresolved labels.

[Missed rows](RELEASE_CUBE.md) obey an exact change-of-rate identity and compete with all hidden contractions.

**[Two extra releases](PAIR_ENERGY.md).** After one exact random
projection the pair solver covers all three-row witnesses touching
the sample. A second-moment overlap criterion for arbitrary matroids
now suffices at twelve times the previous threshold.

Fix an arbitrary basis B of rank q and a strict cheap-first order. Release
each row of B independently with probability p, obtaining S. Contract
B − S and run greedy on everything remaining. Write F(S) for the winners
of this minor, **excluding** the contractions. If G is the true optimum,

    F(S) ⊆ G,       |F(S)| = |S|,       S ⊆ T implies F(S) ⊆ F(T).

Indeed the extra contractions only strengthen the greedy rank tests.
We can exploit the *variation* among the sets F(S) to find many more
winners with just one sample solve.

## The algorithm

Compute F(S) once. At the basis (B − S) ∪ F(S), ask every i in B − S
to nominate the cheapest label of its fundamental cocircuit, including
itself. This takes one batch of [set minima](../../THEORY.md#verification-and-sampling).
Write W(S) for the distinct nominees. Output F(S) ∪ W(S).

In fact the nomination of i is the unique new label in F(S+i) − F(S).
The cocircuit avoids all contractions still in force and all of F(S).
Its minimum wins even after those contractions, by the hyperplane
test. This proves the assertion by monotonicity and the unit size jump.
In particular all the output labels are certified global winners.

## Overlap inequality

For independent samples S,T at the same rate write

    μₓ = Pr[x ∈ F(S)],     hₓ = Pr[x ∈ W(S)],
    I = E |F(S) ∩ F(T)| = ∑ μₓ²,     s = 1−p.

For 0 < p < 1 we have

    s ((1+p)pq/2 − I) ≤ ∑ μₓ hₓ ≤ √(I E|W(S)|).                (1)

For example if I ≤ C p²q and Cp ≤ 1/4 with p ≤ 1/2 then at least
q/(64C) further winners are certified in expectation. The second
sample and the overlap are for analysis only.

### Why variation gives distinct nominations

Fix x and regard f(S) = 1[x ∈ F(S)] as a monotone Boolean function
of the q release coins. Write dᵢ for the probability over the other
coins that changing coin i changes f. Define

    V = μₓ(1−μₓ),     Eₓ = ps ∑ dᵢ,     Aₓ = ps ∑ dᵢ².

The key elementary inequality is 2V ≤ Eₓ + Aₓ. For completeness,
expand f in the products of the centred normalised coins
(1[i ∈ S]−p)/√(ps), one product per subset of coordinates, including
the empty product. By independence these are orthonormal and their
number is the dimension of the space of functions. V is the sum of
squared nonconstant coefficients. The singleton coefficients are
√(ps) dᵢ by conditioning, so their squared sum is Aₓ. Taking the
difference between setting coin i to one and zero removes the factor
for i from each term containing it and multiplies by 1/√(ps).
The mean square difference is dᵢ. Thus Eₓ counts each nonconstant
squared coefficient with multiplicity its degree. Every degree above
one contributes at least twice, proving the inequality.

Whenever i is pivotal and absent, x is nominated. Thus s dᵢ ≤ hₓ,
so s Aₓ ≤ hₓ Eₓ. Consequently

    2s V ≤ (s+hₓ) Eₓ,     2s V ≤ s Eₓ + 2hₓ μₓ.              (2)

For the second inequality multiply the first by s−hₓ when nonnegative,
use s²−hₓ² ≤ s² and V ≤ μₓ, and divide by s. If hₓ > s it holds
directly. Each row flip adds exactly one label, hence ∑ₓ Eₓ = psq.
Summing (2) proves the left side of (1). Cauchy and hₓ² ≤ hₓ give
the other side.

## A sufficient condition with logarithmic loss

Choose any fixed integer t ≥ 1 and put p = 2^(−t), L = t+1.
On every input of two supplied bases partitioning 2q labels, suppose
we can choose a basis B in expected O(q) comparisons such that

    E I ≤ pq/(192 L).                                         (3)

Here the samples are independent **conditional on the same B**.
Then exact optimisation on arbitrary matroids takes Las Vegas
expected linear comparisons. We need no estimate of I at run time.

In fact a weaker condition suffices. Call labels with μₓ > 1/(64L)
frequent, conditional on B. Let m be the expected number of
infrequent labels in F(S), including the choice of B in the expectation.
It suffices that m ≥ 2pq/3. This follows from (3) since the total
frequent mass is at most 64L I for each B.

To see this, sum (2) just on the infrequent labels and average over B.
With u = 1/(64L), w = E|W(S)|, we get

    2s(1−u)m ≤ s²pq + 2u w.

Since 1/2 ≤ s ≤ 1 and u ≤ 1/64, substituting m ≥ 2pq/3 gives
w ≥ 4Lpq. Equivalently, if the batch yields less, **fewer than
64Lpq possible winners carry more than a third of the projected
mass** for a fixed B. This pool is order dependent. The algorithm
does not get its members for free.

### Paying for the exact projection

Use t nested half samples on the projected ground set. Solve the
smallest restriction by an exact recursive call. Working back up,
[filter](../sampling/SAMPLE_CUT.md) each parent with its solved half sample and
make one exact recursive call on the survivors. The rank at each
level is at most |S|. The smallest call has expected size at most
2pq. Each other call has expected size at most 2 E|S| = 2pq by
conditioning on the parent before sampling its child. Total expected
recursive size is at most **2Lpq**. Expected filtering comparisons
sum to O(q) by geometric decay of the sampled ground sets.

Use the [two-basis reduction](PARTIAL_STEP.md) on an arbitrary
n-label problem. At each step the current size is at most 4q, and
the expected number of sound decisions is at least 4Lpq. Conditional
on the current instance the expected recursive volume is at most
half the expected number of decisions. Summing until all labels are
settled costs O(n) expected local comparisons and at most n/2 in
expected child size. As usual generate the calls with mathematical
exact answers first. The expected total size over the resulting
tree is at most 2n, so it is finite almost surely. This argument
allows a padded child larger than its parent.

## Where it helps and where it fails

For q parallel pairs with one label per pair in B, F(S) picks exactly
the cheaper partner of each released row. I = p²q. This remains true
when B consists entirely of losers, so no released row itself survives
in the sense of [unequal release](../certificates/UNEQUAL_RELEASE.md). Here W settles
all remaining pairs.

For a uniform matroid with all outsiders cheaper than B, F(S) always
takes the cheapest |S| outsiders. Thus I = E min(|S|,|T|) is at least
pq − √(pq/2) by the variance of the difference. At most one further
winner is nominated. Choosing B by median selection fixes this case.
We do not have a general way to choose the basis to avoid concentration
or to use the concentrated pool cheaply.

[ReleaseOverlap.lean](../../LinearMatroid/ReleaseOverlap.lean) checks the
spectral sum inequality given coefficient energies, pivotal cap,
absorption and threshold arithmetic. The product expansion, matroid
interpretation and recursion are written proofs.
[scripts/check_release_overlap.py](../../scripts/check_release_overlap.py) checks the
nomination identity and both bounds in (1) with exact probabilities
at p = 1/4 on small binary instances.
