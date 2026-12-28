# Sampling a graph of possible comparisons

[Priced witnesses](PRICED_WITNESS.md) avoid reporting first
pivots. For public prices the expected bill is at most 1+ε times
the maximum active matching price. Computing many covers together
costs expected O(n plus the sum of minimum cover sizes).

[Ticket covers](TICKET_COVER.md) give the bounds for all rational p on
row subsets in expected linear comparisons without a transversal
solve. The edge-specific witness guarantee below is stronger.

Suppose we can specify many potentially useful comparisons. On the
actual input some point the right way. Can we use many of them while
limiting the influence of any small collection of misleading labels?

Let there be m rows and n keys. Row i has a known neighbourhood Nᵢ
of keys and a threshold label tᵢ. An edge iy is *valid* if y belongs
to Nᵢ and is cheaper than tᵢ. Write ν for the maximum matching size
in this hidden bipartite graph. The threshold labels may themselves
be keys. Use the usual strict order, giving the threshold priority
over a copy of the very same key.

**Theorem.** For any 0 < p ≤ 1 we can report a set R of rows with
one valid edge per reported row, and a set K of keys, satisfying

* R and K cover every valid edge, on every run.
* E|K| = p E|R| and hence E|R| ≥ ν/(1+p).
* For **any fixed subset of edges** B, the expected number of
  reported edges in B is at most ν(B)/p, where ν(B) counts a
  maximum matching of valid edges in B.

The set B may depend on all the weights but must be fixed before
sampling. In particular any fixed key is used at most 1/p times
in expectation. There is no pointwise bound on its multiplicity.
The reported edges themselves need not form a matching.

The cost is one exact transversal matroid solve of expected rank pm
on at most n+m labels plus expected O(n+m) comparisons. For p a
small constant this gives a reduction to recursive calls of small
total size, **not an unconditional linear bound**. See below for
how to pay for these calls and for the application to noisy guesses.

## Private fallback keys

Add one private key dᵢ to row i at its threshold. For every row set
S, let F(S) be the cheapest basis of the transversal matroid of the
rows in S. Independent sets are keys matchable into S. The private
keys ensure rank |S|. Choose a canonical assignment of F(S) to S
by any fixed unweighted rule. Let K(S) be the real keys in F(S).

Every assigned real edge is valid. Otherwise replace the real key
in that row by its cheaper private key, which is unused because it
has only that row. This would improve F(S).

Sample each row independently with probability p. Return K = K(S).
For **every** row i look at the canonical assignment for S+i. Report
i with its assigned key if this key is real. The canonical rule must
depend only on the enlarged row set and its basis. The same enlarged
set must get the same assignment regardless of which row led to it.

### How to compute every enlarged answer

The full transversal matroid has all private keys as a basis.
Contract the private keys of rows outside S. This occupies exactly
those rows, giving the sampled problem. Releasing a row removes one
contraction. Each previously selected label remains selected since
its greedy test now has weakly fewer predecessors, counting the
contracted labels. Thus for i outside S,

    F(S+i) = F(S) + zᵢ.

Take the cheapest key outside F(S) that can augment it in the
enlarged graph. This works because the enlarged optimum contains
F(S). The candidate sets require no weights, and all the minima
together cost expected O(n+m) comparisons by
[set extrema](../../THEORY.md#verification-and-sampling). No matching order
or internal sorting of F(S) is needed.

The new key need not be adjacent to i. For a < b < c and high
thresholds, start with row {a,b} and add row {a,c}. The new key
is b. It goes to the old row and a goes to the new one. Reporting
the increment itself would be incorrect.

### Cover and expected loads

If i is unreported, F(S+i) contains dᵢ. A valid neighbour y outside
K(S) could replace dᵢ, since y is absent from F(S+i) and is cheaper.
This contradiction proves coverage.

For any fixed B let b(T,i) indicate that i belongs to T and receives
a real edge in B in the canonical assignment for T. The event
b(S+i,i) ignores the coin for i. Therefore

    E ∑ᵢ b(S+i,i) = (1/p) E ∑ᵢ b(S,i) ≤ ν(B)/p.

The right sum counts part of **one matching**. Taking B to be all
edges gives the claimed equality for |K|. Taking B to consist of
the edges at one key y gives expected load Pr[y ∈ K]/p. Since any
cover has size at least ν, the lower bound follows.

As a standalone consequence, for a list of proposed inequalities
y < tᵢ one can instead search for violations by reversing the weight
order. If the violation graph has maximum matching size h, the
resulting cover has expected size at most (1+1/p)h. Deleting the
corresponding original labels leaves every proposed inequality true.
If labels occur in several roles, take the union of the selected
labels. This last use assumes one row per threshold label.

## A sufficient condition for general matroid optimisation

On two supplied disjoint bases of size q each, use one row per label
and the same 2q labels as keys. Let tᵢ be the row's own label and
interpret a valid edge as a prediction that its row loses. For
predictions of winners simply reverse the comparison order.

Fix d ≥ 1 and choose a constant t ≥ 1 with 2^t ≥ 4096 d(t+2).
Put p = 2^(−t). It suffices to prepare neighbourhoods in expected
O(q) comparisons such that on each input

    E ν ≥ q/d,       E ν(wrong rows) ≤ p q/(384 d).

The second matching uses only edges incident with rows whose
predicted status is wrong. Neither matching has to be found.
On conditioning on the preparation and taking fresh samples, the
expected [noisy score](NOISY.md) is at least

    q/((1+p)d) − 96 q/(384d) ≥ q/(4d).

Choose the polarity as needed by dualising the two-basis problem.

**Paying for the auxiliary solve.** Use [nested half samples](../projections/RELEASE_OVERLAP.md#paying-for-the-exact-projection)
for t levels on the sampled transversal. The expected smallest
ground size is at most 4pq. Filtering back up, each exact recursive
call on survivors has expected size at most twice the expected rank,
hence at most 4pq. The total expected child size is at most
4(t+1)pq, and filtering costs expected O(q) by the geometric sum.

The [noisy reduction](NOISY.md) gives an expected total active size
at most 16dn per prediction pass on n labels. Each q is at most the
corresponding active size. Including the exact repair children, the
combined expected child size ratio is at most

    233/240 + 64d(t+1)p < 1.

As in [transversal nominations](TRANSVERSAL_NOMINATION.md), this
analysis first defines the call tree with exact answers and fresh
coins. Geometric decay implies almost sure termination and expected
linear comparisons. A construction of the required neighbourhoods
on every instance remains open.

## Application to an unreliable order

Guess sets D(x) of predecessors. They need not form a partial order.
Put y in the neighbourhood of x whenever y differs from x and

    D(x) ∪ D(y) ∪ {y} spans x.

This is the [redirection test](../lower-bounds/REDIRECT.md), now with untrusted
input. Let H be any set of h labels meeting every incorrect guessed
inequality. Then

    ν(wrong rows) ≤ r(H) + h ≤ 2h.

Indeed write G for the actual optimum and J for the optimum after
contracting H. The latter is contained in G by diminishing returns
and |G − J| = r(H). If a valid edge xy has y outside H and x in J,
all its proposed predecessors outside H really precede x. After
contraction the test would force x to lose, a contradiction.
Thus the wrong edges are covered by the rows G − J and the keys H.
This avoids paying for each use of a wrong predecessor individually.

For instance expected h ≤ pq/(768d) and expected ν ≥ q/d suffice.
There is no requirement to identify H. A single corrupt key may
appear in every row. Unrestricted use of row minima could then
give a wrong prediction in every row.

## Checks

[ThresholdCover.lean](../../LinearMatroid/ThresholdCover.lean) proves the
sampling identity, matching and cover arithmetic, persistence of
greedy choices under release, the rank test for a cheaper replacement,
and the contraction argument for unreliable orders. The transversal
interpretation, canonical matching implementation and cost analysis
are mathematical proofs. [The threshold checker](../../scripts/check_threshold_cover.py)
enumerates sample sets on small systems. [The companion checker](../../scripts/check_repeat_rows.py)
also tests the version without dummies, including rerouted keys and
hidden sets of blockers.
