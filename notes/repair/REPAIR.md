# Repairing a prediction on an arbitrary matroid

**Update.** [Shared sample repair](SQUARE_REPAIR.md) saves a factor of
1 + log log n in the error term below.

The [restriction-cover question](../lower-bounds/COVERS.md#what-survives-the-obstruction)
asks whether one can repair a basis missing k winners in O(n + k polylog n)
comparisons. **Yes.** For any proposed basis B, write G for the minimum
basis in strict order and k = |G − B|. There is a Las Vegas algorithm using

    O(n + k log n (1 + log log n)²)

expected weight comparisons on each input (n ≥ 2). It needs neither k
nor a list of suspected errors. All unweighted matroid operations are free.
The prediction can even be an arbitrary subset if k is taken to be the
larger of the two directional errors.

Consequently a linear expected comparison algorithm producing a prediction
with expected O(n / (log n (1 + log log n)²)) errors suffices for exact
linear expected optimisation. Use fresh randomness in the repair. The
prediction can be wrong on every run and need certify no individual label.
With a fresh predictor on every minor, [constant error](PREDICT.md)
already suffices. Finding such a predictor remains open.

## Sample just the predicted losers

Write X = E − B. Include each member of X independently with probability
p in S. Solve the restriction to B ∪ S, retaining the prediction B.
Use its optimum to filter X, keeping the set K of labels x not spanned
by strictly cheaper members of that optimum. Solve the restriction to
B ∪ K with the same prediction. Return this second answer.

Both calls are exact. The sampled optimum spans the sampled ground set
at every weight prefix, by greedy. So the filter is equivalent to testing
against all cheaper members of B ∪ S. In particular every true outside
winner survives. The [set maxima filter](../../THEORY.md#verification-and-sampling)
takes expected O(|E|) comparisons even for a deficient sample.

**Hereditary error bound.** In any restriction retaining B, each true
winner in B still wins, since there are fewer cheaper competitors. The
rank cannot rise. Thus neither the number of missed winners nor the
number of incorrectly predicted winners increases. This applies to both
children, for every outcome. Passing to the dual with reversed priorities
and complementing the prediction interchanges the errors.

**Sampling identity.** For each x in X, survival ignores its own coin.
The survivors in S are precisely the sampled optimum's members outside B.
Hence

    p E|K| = E|K ∩ S| = E|opt(B ∪ S) − B| ≤ k.

Ordinary sampling charges the rank here. Keeping the prediction replaces
that charge by its error. The two calls still pay for B twice.

## Alternate directions before recursing

At each internal node apply the split above, implementing **each** of its
two solves by a split in the reversed dual of that child. Recurse on the
four resulting problems, complementing answers back when returning from
the dual. Run the calls in dependency order. Each filter waits for its
sampled answer. The depth is prescribed, so identical child and parent
sizes pose no termination issue.

If the parent has size m and the first split leaves exterior sizes s and
u, the dual predictions have sizes s and u. The dual exteriors both have
size |B|. Conditional on the respective inputs the second splits therefore
pay at most 2s + p|B| + k/p and 2u + p|B| + k/p in expected child sizes.
Use iterated expectation, since the second input can depend on the first
solve. As E(s+u) ≤ p|X| + k/p, the four grandchildren have total size M
satisfying

    E M ≤ 2pm + 4k/p.

The three filters together cost expected O(m) since neither first child
is larger than m. Call these two splits in opposite directions one level.
For constant p < 1/2 we have geometric shrinkage down to the error scale.
To avoid too many small calls we vary p.

## The schedule

Let L = 2 ceil(log₂ n) and D₀ = 2, Dⱼ₊₁ = Dⱼ². Start at the smallest
h with Dₕ ≥ L. At height j+1 use p = 1/(4Dⱼ) in both directions.
At height zero sort and run greedy. Measure expected comparisons in units
large enough that all filters at a level cost at most m per node and
sorting costs at most Lm/2 per leaf.

For a node at height j the expected cost is at most

    (2 + L/Dⱼ) m + aⱼ L k,      a₀ = 0,    aⱼ₊₁ = 4aⱼ + 48.

The leaf bound holds by sorting. Put D = Dⱼ < L. The induction step costs

    m + (2 + L/D) (m/(2D) + 16Dk) + 4aⱼ L k.

The coefficient of m is at most 2 + L/D² and the extra error term
is at most 48Lk. At the root L/Dₕ ≤ 1 and aₕ = 16(4ʰ − 1).
Since Dⱼ = 2^(2^j), we have 4ʰ = O((1 + log L)²), as claimed.
A comparison budget of order n log n followed by sorting on exhaustion
also caps worst-case cost while preserving the expected bound by Markov.

## Proof status

[Repair.lean](../../LinearMatroid/Repair.lean) proves both error
inequalities for nested restrictions, exactness of the filtered restriction,
and the expected survivor bound by explicitly summing biased coins for
p = 1/(c+1).
It also proves the arithmetic induction step after clearing denominators.
The dual recursion, connection to the set maxima algorithm and asymptotic
analysis are written proofs. There is no RAM bound here.

[scripts/check_repair.py](../../scripts/check_repair.py) checks the recursive calls against
greedy on 1,000 binary instances, including dependent predictions and
deficient samples. It uses direct rank tests to check the logic, so it
does not measure the comparison bound.
